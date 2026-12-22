/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of the E-matching utility.
 */

#include "theory/quantifiers/induction/e_match.h"

#include <algorithm>
#include <iterator>
#include <ostream>

#include "expr/node_algorithm.h"

namespace cvc5::internal::theory::quantifiers::induction {

EMatch::Pattern::Pattern(const TNode pat)
    : d_pat(pat),
      d_cands(),
      d_nextCandPosn(0),
      d_subPatPosns(),
      d_varPosns(),
      d_groundPosns(),
      d_boundPosns(),
      d_subPatIdxs()
{
  populateSubPatVarGroundPosns();
}

void EMatch::Pattern::populateSubPatVarGroundPosns()
{
  for (size_t i = 0; i < d_pat.getNumChildren(); ++i)
  {
    const Node child = d_pat[i];

    if (child.getKind() == Kind::BOUND_VARIABLE)
    {
      d_varPosns.push_back(i);
    }
    else if (expr::hasBoundVar(child))
    {
      d_subPatPosns.push_back(i);
    }
    else
    {
      d_groundPosns.push_back(i);
    }
  }
}

void EMatch::Pattern::reset(const TNode eqc,
                            CandidateCallback* callback,
                            EqualityEngine* ee)
{
  populateCands(eqc, callback, ee);
  d_nextCandPosn = 0;
  d_boundPosns.clear();
}

void EMatch::Pattern::populateCands(const TNode eqc,
                                    CandidateCallback* callback,
                                    EqualityEngine* ee)
{
  d_cands.clear();

  const TypeNode patType = d_pat.getType();
  const TypeNode eqcType = eqc.getType();
  if (patType == eqcType)
  {
    if (d_pat.hasOperator())
    {
      TNode patternOperator = d_pat.getOperator();
      const size_t patternNumChildren = d_pat.getNumChildren();

      for (EqClassIterator termI = EqClassIterator(eqc, ee);
           !termI.isFinished();
           ++termI)
      {
        const Node term = *termI;

        if (term.hasOperator() && term.getOperator() == patternOperator
            && term.getNumChildren() == patternNumChildren
            && callback->consider(term) && checkGroundPosns(term, ee))
        {
          d_cands.push_back(term);
        }
      }
    }
    else if (d_pat.getKind() == Kind::BOUND_VARIABLE
             || (ee->hasTerm(d_pat) && ee->areEqual(d_pat, eqc)))
    {
      for (EqClassIterator termI = EqClassIterator(eqc, ee);
           !termI.isFinished();
           ++termI)
      {
        const Node term = *termI;

        if (callback->consider(term))
        {
          d_cands.push_back(term);
        }
      }
    }
  }
}

bool EMatch::Pattern::checkGroundPosns(const TNode term, EqualityEngine* ee)
{
  for (Positions::const_iterator posnI = d_groundPosns.cbegin();
       posnI != d_groundPosns.cend();
       ++posnI)
  {
    const size_t posn = *posnI;
    const Node termChild = term[posn];
    const Node patChild = d_pat[posn];
    if (ee->hasTerm(patChild) && ee->hasTerm(termChild)
        && ee->areEqual(patChild, termChild))
    {
      continue;
    }
    else if (patChild == termChild)
    {
      continue;
    }
    else
    {
      return false;
    }
  }

  return true;
}

EMatch::MaybeJobs EMatch::Pattern::next(Subs& subs, EqualityEngine* ee)
{
  for (; d_nextCandPosn != d_cands.size(); ++d_nextCandPosn)
  {
    const Node cand = d_cands[d_nextCandPosn];

    if (d_pat.hasOperator())
    {
      MaybePositionToNode mappings = getMappings(cand, subs, ee);

      if (mappings)
      {
        commitMappings(*mappings, subs);
        Jobs newJobs = getNewJobs(cand, ee);
        ++d_nextCandPosn;
        return MaybeJobs(newJobs);
      }
    }
    else if (d_pat.getKind() == Kind::BOUND_VARIABLE)
    {
      subs.add(d_pat, cand);
      ++d_nextCandPosn;
      return MaybeJobs(std::vector<Job>());
    }
    else
    {
      ++d_nextCandPosn;
      return MaybeJobs(std::vector<Job>());
    }
  }

  return MaybeJobs();
}

EMatch::MaybePositionToNode EMatch::Pattern::getMappings(const TNode cand,
                                                         Subs& subs,
                                                         EqualityEngine* ee)
{
  using PositionToPair = std::unordered_map<size_t, std::pair<Node, Node>>;
  PositionToPair mappings;

  for (Positions::const_iterator posnI = d_varPosns.begin();
       posnI != d_varPosns.end();
       ++posnI)
  {
    const size_t posn = *posnI;
    const Node var = d_pat[posn];
    const Node img = cand[posn];
    const bool varInSubs = subs.contains(var);
    const PositionToPair::const_iterator prevEntry = std::find_if(
        mappings.cbegin(), mappings.cend(), [var](const auto& entry) {
          return entry.second.first == var;
        });
    const bool varInMappings = prevEntry != mappings.cend();
    const Node prevImg =
        varInMappings ? (*prevEntry).second.second : Node::null();

    Assert(varInSubs ? ee->hasTerm(subs.getSubs(var)) : true);
    Assert(varInMappings ? ee->hasTerm(prevImg) : true);
    Assert(ee->hasTerm(img));

    if ((varInSubs && !ee->areEqual(subs.getSubs(var), img))
        || (varInMappings && !ee->areEqual(prevImg, img)))
    {
      return MaybePositionToNode();
    }
    else if (!varInSubs && !varInMappings)
    {
      mappings[posn] = {var, img};
    }
  }

  PositionToNode outMappings;
  std::transform(mappings.begin(),
                 mappings.end(),
                 std::inserter(outMappings, outMappings.begin()),
                 [](const auto& entry) {
                   return std::pair<size_t, Node>{entry.first,
                                                  entry.second.second};
                 });

  return MaybePositionToNode(outMappings);
}

void EMatch::Pattern::commitMappings(const PositionToNode& mappings, Subs& subs)
{
  for (PositionToNode::const_iterator entry = mappings.begin();
       entry != mappings.end();
       ++entry)
  {
    const size_t boundPosn = std::get<0>(*entry);
    const Node img = std::get<1>(*entry);
    subs.add(d_pat[boundPosn], img);
    d_boundPosns.push_back(boundPosn);
  }
}

EMatch::Jobs EMatch::Pattern::getNewJobs(const TNode cand, EqualityEngine* ee)
{
  Jobs result;

  for (size_t i = 0; i < d_subPatPosns.size(); ++i)
  {
    const size_t jobIdx = d_subPatIdxs[i];
    const Node jobEqc = ee->getRepresentative(cand[d_subPatPosns[i]]);
    result.emplace_back(jobIdx, jobEqc);
  }

  return result;
}

void EMatch::Pattern::addChildren(Patterns& subPats)
{
  for (Positions::const_iterator posnI = d_subPatPosns.cbegin();
       posnI != d_subPatPosns.cend();
       ++posnI)
  {
    const size_t posn = *posnI;
    const Node subPat = d_pat[posn];
    d_subPatIdxs.push_back(subPats.size());
    subPats.emplace_back(std::make_unique<Pattern>(subPat));
  }
}

void EMatch::Pattern::backtrack(Subs& subs)
{
  if (d_pat.hasOperator())
  {
    for (Positions::const_iterator posnI = d_boundPosns.cbegin();
         posnI != d_boundPosns.cend();
         ++posnI)
    {
      subs.erase(d_pat[*posnI]);
    }
  }
  else if (d_pat.getKind() == Kind::BOUND_VARIABLE)
  {
    subs.erase(d_pat);
  }

  d_boundPosns.clear();
}

EMatch::EMatch(const TNode pat, CandidateCallback* callback, EqualityEngine* ee)
    : d_pat(pat), d_callback(callback), d_ee(ee), d_cursor(0)
{
  populateSubPats();
}

void EMatch::populateSubPats()
{
  d_subPats.emplace_back(std::make_unique<Pattern>(d_pat));

  for (size_t i = 0; i < d_subPats.size(); ++i)
  {
    d_subPats.at(i)->addChildren(d_subPats);
  }
}

void EMatch::reset(const TNode eqc)
{
  Assert(d_ee->hasTerm(eqc) && d_ee->getRepresentative(eqc) == eqc);

  d_cursor = 0;
  d_subPats.at(0)->reset(eqc, d_callback, d_ee);
  d_subs.clear();
}

EMatch::MaybeSubs EMatch::next()
{
  while (d_cursor < d_subPats.size())
  {
    if (TraceIsOn("e-match"))
    {
      debugPrintState(Trace("e-match"));
    }

    MaybeJobs jobs = d_subPats.at(d_cursor)->next(d_subs, d_ee);

    if (jobs)
    {
      ++d_cursor;

      for (Jobs::const_iterator entry = jobs->cbegin(); entry != jobs->cend();
           ++entry)
      {
        const size_t idx = std::get<0>(*entry);
        const Node eqc = std::get<1>(*entry);
        d_subPats.at(idx)->reset(eqc, d_callback, d_ee);
      }
    }
    else if (d_cursor > 0)
    {
      d_subPats.at(d_cursor)->d_nextCandPosn = 0;

      --d_cursor;

      d_subPats.at(d_cursor)->backtrack(d_subs);
    }
    else
    {
      break;
    }
  }

  if (TraceIsOn("e-match"))
  {
    debugPrintState(Trace("e-match"));
  }

  MaybeSubs result;
  if (d_cursor > 0)
  {
    result = MaybeSubs(d_subs);
    --d_cursor;
    d_subPats.at(d_cursor)->backtrack(d_subs);
  }

  return result;
}

void EMatch::debugPrintCandidate(const size_t patternPosition, ostream& out)
{
  const size_t nextCandidatePosition =
      d_subPats[patternPosition]->d_nextCandPosn;

  if (nextCandidatePosition == 0)
  {
    out << "X";
  }
  else
  {
    out << d_subPats[patternPosition]->d_cands[nextCandidatePosition - 1];
  }
}

void EMatch::debugPrintState(ostream& out)
{
  out << "EMatch::debugPrintState {" << std::endl;
  out << "[";
  if (!d_subPats.empty())
  {
    if (d_cursor == 0)
    {
      out << "!";
    }
    out << d_subPats[0]->d_pat << " with ";
    debugPrintCandidate(0, out);
  }
  for (size_t i = 1; i < d_subPats.size(); ++i)
  {
    out << ", ";
    if (d_cursor == i)
    {
      out << "!";
    }
    out << d_subPats[i]->d_pat << " with ";
    debugPrintCandidate(i, out);
  }
  out << "]";
  if (d_cursor == d_subPats.size())
  {
    out << "!";
  }
  out << std::endl;
  out << d_subs << std::endl;
  out << "}" << std::endl;
}

}  // namespace cvc5::internal::theory::quantifiers::induction
