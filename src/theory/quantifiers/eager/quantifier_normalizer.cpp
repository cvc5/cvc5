/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The quantified variables of the eager E-matching core.
 *
 * Not ported from Z3: original cvc5 code.
 */

#include "theory/quantifiers/eager/quantifier_normalizer.h"

#include <sstream>

#include "expr/bound_var_manager.h"
#include "expr/node_algorithm.h"
#include "expr/node_manager.h"

namespace cvc5::internal {
namespace theory::quantifiers::eager {

QuantifierNormalizer::QuantifierNormalizer(NodeManager* nm) : d_nm(nm) {}

Node QuantifierNormalizer::mkVar(uint32_t idx, const TypeNode& tn)
{
  std::stringstream ss;
  ss << "ev" << idx;
  Node v = d_nm->getBoundVarManager()->mkBoundVar(
      BoundVarId::EAGER_QUANT_VAR,
      BoundVarManager::getCacheValue(d_nm, idx),
      ss.str(),
      tn);
  v.setAttribute(QuantVarLevelAttr(), static_cast<uint64_t>(idx) + 1);
  return v;
}

Node QuantifierNormalizer::normalize(TNode n)
{
  auto it = d_cache.find(n);
  if (it != d_cache.end())
  {
    return it->second;
  }
  std::unordered_map<Node, Node> subs;
  std::unordered_map<TNode, Node> visited;
  Node ret = normalizeRec(n, 0, subs, visited);
  d_cache[n] = ret;
  return ret;
}

Node QuantifierNormalizer::normalizeRec(
    TNode n,
    uint32_t depth,
    std::unordered_map<Node, Node>& subs,
    std::unordered_map<TNode, Node>& visited)
{
  if (n.getKind() == Kind::BOUND_VARIABLE)
  {
    auto it = subs.find(n);
    return it != subs.end() ? it->second : Node(n);
  }
  // Ground subterms are already canonical. This is the common case by far and
  // keeps normalization proportional to the quantified part of the input.
  if (!expr::hasBoundVar(n))
  {
    return n;
  }
  auto itv = visited.find(n);
  if (itv != visited.end())
  {
    return itv->second;
  }
  if (isQuantifier(n))
  {
    TNode bvl = n[0];
    size_t numDecls = bvl.getNumChildren();
    // Save any bindings we are about to shadow, so that an inner binder
    // reusing a variable node of an outer one behaves correctly.
    std::vector<std::pair<Node, Node>> shadowed;
    std::vector<Node> newVars;
    for (size_t i = 0; i < numDecls; i++)
    {
      Node v = bvl[i];
      auto it = subs.find(v);
      if (it != subs.end())
      {
        shadowed.emplace_back(v, it->second);
      }
      Node cv = mkVar(static_cast<uint32_t>(depth + i), v.getType());
      newVars.push_back(cv);
      subs[v] = cv;
    }
    uint32_t newDepth = depth + static_cast<uint32_t>(numDecls);
    std::vector<Node> children;
    children.push_back(d_nm->mkNode(Kind::BOUND_VAR_LIST, newVars));
    // the scope of n has its own depth and substitution
    std::unordered_map<TNode, Node> visitedBody;
    children.push_back(normalizeRec(n[1], newDepth, subs, visitedBody));
    if (n.getNumChildren() == 3)
    {
      // the patterns, whose terms are normalized as any other; the other
      // annotations, such as :qid, do not mention the bound variables
      children.push_back(normalizeRec(n[2], newDepth, subs, visitedBody));
    }
    // Restore the substitution.
    for (size_t i = 0; i < numDecls; i++)
    {
      subs.erase(bvl[i]);
    }
    for (const std::pair<Node, Node>& p : shadowed)
    {
      subs[p.first] = p.second;
    }
    Node ret = d_nm->mkNode(n.getKind(), children);
    visited[n] = ret;
    return ret;
  }
  std::vector<Node> children;
  if (n.getMetaKind() == kind::metakind::PARAMETERIZED)
  {
    // the operator may be, or contain, a bound variable in higher-order logic
    children.push_back(normalizeRec(n.getOperator(), depth, subs, visited));
  }
  for (const Node& nc : n)
  {
    children.push_back(normalizeRec(nc, depth, subs, visited));
  }
  Node ret = d_nm->mkNode(n.getKind(), children);
  visited[n] = ret;
  return ret;
}

}  // namespace theory::quantifiers::eager
}  // namespace cvc5::internal
