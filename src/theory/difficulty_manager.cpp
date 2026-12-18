/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Difficulty manager.
 */

#include "theory/difficulty_manager.h"

#include <unordered_map>

#include "expr/node_algorithm.h"
#include "options/smt_options.h"
#include "smt/env.h"
#include "theory/relevance_manager.h"
#include "theory/theory_model.h"
#include "util/rational.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {

DifficultyManager::DifficultyManager(Env& env,
                                     RelevanceManager* rlv,
                                     Valuation val)
    : EnvObj(env),
      d_rlv(rlv),
      d_input(userContext()),
      d_lemma(userContext()),
      d_val(val),
      d_dfmap(userContext())
{
}

void DifficultyManager::notifyInputAssertions(
    const std::vector<Node>& assertions)
{
  for (const Node& a : assertions)
  {
    d_input.insert(a);
  }
}

void DifficultyManager::getDifficultyMap(std::map<Node, Node>& dmap,
                                         bool includeLemmas)
{
  NodeManager* nm = nodeManager();
  for (const std::pair<const Node, uint64_t> p : d_dfmap)
  {
    if (!includeLemmas)
    {
      if (d_input.find(p.first) == d_input.end())
      {
        continue;
      }
    }
    dmap[p.first] = nm->mkConstInt(Rational(p.second));
  }
}

uint64_t DifficultyManager::getCurrentDifficulty(const Node& n) const
{
  NodeUIntMap::const_iterator it = d_dfmap.find(n);
  if (it != d_dfmap.end())
  {
    return it->second;
  }
  return 0;
}

void DifficultyManager::notifyLemma(Node n, bool inFullEffortCheck)
{
  d_lemma.insert(n);
  // compute if we should consider the lemma
  bool considerLemma = false;
  if (options().smt.difficultyMode
      == options::DifficultyMode::LEMMA_LITERAL_ALL)
  {
    considerLemma = true;
  }
  else if (options().smt.difficultyMode
           == options::DifficultyMode::LEMMA_LITERAL)
  {
    considerLemma = inFullEffortCheck;
  }
  if (!considerLemma)
  {
    return;
  }
  Trace("diff-man") << "notifyLemma: " << n << std::endl;
  // As before, visit a top-level implication as a disjunction.
  if (n.getKind() == Kind::IMPLIES)
  {
    n = nodeManager()->mkNode(Kind::OR, n[0].negate(), n[1]);
  }

  // Discover each subformula once in breadth-first order. Keep the first
  // occurrence order of the literals, since asking for an explanation can
  // affect subsequent explanations. Count parallel edges separately.
  struct Counts
  {
    size_t d_incoming = 0;
    uint64_t d_paths = 0;
  };
  std::unordered_map<TNode, Counts> counts;
  std::vector<TNode> literals;
  std::vector<TNode> visit{n};
  for (size_t i = 0; i < visit.size(); ++i)
  {
    TNode cur = visit[i];
    if (!expr::isBooleanConnective(cur))
    {
      literals.push_back(cur);
      continue;
    }
    for (TNode child : cur)
    {
      if (++counts[child].d_incoming == 1)
      {
        visit.push_back(child);
      }
    }
  }

  // A shared subformula may occur at different depths. Propagate its path
  // count only after all incoming edges have contributed.
  visit.resize(1);
  counts[n].d_paths = 1;
  while (!visit.empty())
  {
    TNode cur = visit.back();
    visit.pop_back();
    if (!expr::isBooleanConnective(cur))
    {
      continue;
    }
    uint64_t paths = counts.at(cur).d_paths;
    for (TNode child : cur)
    {
      Counts& c = counts.at(child);
      c.d_paths += paths;
      if (--c.d_incoming == 0)
      {
        visit.push_back(child);
      }
    }
  }

  for (TNode nc : literals)
  {
    TNode exp = d_rlv->getExplanationForRelevant(nc);
    Trace("diff-man-debug")
        << "Check literal: " << nc << ", has reason = " << (!exp.isNull())
        << std::endl;
    // could be input assertion or lemma
    if (!exp.isNull())
    {
      incrementDifficulty(exp, counts.at(nc).d_paths);
    }
  }
}

bool DifficultyManager::needsCandidateModel() const
{
  return options().smt.difficultyMode == options::DifficultyMode::MODEL_CHECK;
}

void DifficultyManager::notifyCandidateModel(TheoryModel* m)
{
  Assert(needsCandidateModel());
  Trace("diff-man") << "DifficultyManager::notifyCandidateModel, #input="
                    << d_input.size() << " #lemma=" << d_lemma.size()
                    << std::endl;
  for (size_t i = 0; i < 2; i++)
  {
    NodeSet& ns = i == 0 ? d_input : d_lemma;
    for (const Node& a : ns)
    {
      // check if each input is satisfied
      Node av = m->getValue(a);
      if (av.isConst() && av.getConst<bool>())
      {
        continue;
      }
      Trace("diff-man") << "  not true: " << a << std::endl;
      // not satisfied, increment counter
      incrementDifficulty(a);
    }
  }
  Trace("diff-man") << std::endl;
}
void DifficultyManager::incrementDifficulty(TNode a, uint64_t amount)
{
  Assert(a.getType().isBoolean());
  Trace("diff-man") << "incrementDifficulty: " << a << " +" << amount
                    << std::endl;
  d_dfmap[a] = d_dfmap[a] + amount;
}

}  // namespace theory
}  // namespace cvc5::internal
