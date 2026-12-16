/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of proof node algorithm utilities.
 */

#include "proof/proof_node_algorithm.h"

#include <algorithm>

#include "expr/aci_norm.h"
#include "proof/proof.h"
#include "proof/proof_checker.h"
#include "proof/proof_node.h"
#include "proof/proof_node_manager.h"
#include "proof/proof_rule_checker.h"
#include "rewriter/rewrites.h"
#include "theory/arith/arith_poly_norm.h"
#include "theory/builtin/generic_op.h"
#include "theory/quantifiers/term_util.h"

namespace cvc5::internal {
namespace expr {

namespace {

/**
 * Get the rewrite rule that swaps the two children of a binary commutative
 * term of kind k, or ProofRewriteRule::NONE if no such rule is available.
 */
ProofRewriteRule getCommRule(Kind k)
{
  switch (k)
  {
    case Kind::EQUAL: return ProofRewriteRule::EQ_SYMM;
    case Kind::XOR: return ProofRewriteRule::BOOL_XOR_COMM;
    default: break;
  }
  return ProofRewriteRule::NONE;
}

/**
 * Reorder the children of an n-ary AC term, or of a binary commutative term
 * for which getCommRule returns a rule, using the provided ordering.
 *
 * This is used by proveEqualityWithRewriteSteps to make its pre-rewrite
 * normalization align with a desired ordering. If the ordering does not apply,
 * or the reordered term is not related to the original by ACI normalization
 * (resp. by the commutativity rule), this returns n unchanged.
 */
Node getOrderedACITerm(const Node& n,
                       const EqualityNodeLessCallback& orderChildren)
{
  if (!orderChildren || n.getNumChildren() < 2)
  {
    return n;
  }
  if (n.getNumChildren() == 2
      && getCommRule(n.getKind()) != ProofRewriteRule::NONE)
  {
    if (orderChildren(n[1], n[0]))
    {
      return n.getNodeManager()->mkNode(n.getKind(), n[1], n[0]);
    }
    return n;
  }
  if (!theory::quantifiers::TermUtil::isAssoc(n.getKind(), true)
      || !theory::quantifiers::TermUtil::isComm(n.getKind(), true))
  {
    return n;
  }
  std::vector<Node> children;
  children.insert(children.end(), n.begin(), n.end());
  std::sort(children.begin(), children.end(), orderChildren);
  bool changed = false;
  for (size_t i = 0, size = children.size(); i < size; ++i)
  {
    if (children[i] != n[i])
    {
      changed = true;
      break;
    }
  }
  if (!changed)
  {
    return n;
  }
  Node sn = n.getNodeManager()->mkNode(n.getKind(), children);
  return expr::isACINorm(n, sn) ? sn : n;
}

/**
 * Add a step to cdp for eq, which is an equality between a term and its
 * reordering computed by getOrderedACITerm (or vice versa). For binary
 * commutative terms, we use the commutativity rewrite rule if the rewrite
 * database is available, or MACRO_SR_PRED_INTRO otherwise, if eq rewrites to
 * true. For AC terms we use ACI_NORM. Returns true if a step was added.
 */
bool addOrderedTermStep(Env& env, CDProof& cdp, const Node& eq)
{
  Assert(eq.getKind() == Kind::EQUAL);
  const Node& lhs = eq[0];
  ProofRewriteRule prr = getCommRule(lhs.getKind());
  if (prr == ProofRewriteRule::NONE || lhs.getNumChildren() != 2)
  {
    cdp.addStep(eq, ProofRule::ACI_NORM, {}, {eq});
    return true;
  }
  ProofChecker* pc = env.getProofNodeManager()->getChecker();
  if (pc->getRewriteDatabase() != nullptr)
  {
    NodeManager* nm = lhs.getNodeManager();
    cdp.addStep(eq,
                ProofRule::DSL_REWRITE,
                {},
                {rewriter::mkRewriteRuleNode(nm, prr), lhs[0], lhs[1]});
    return true;
  }
  // otherwise, we use rewriting
  Node eqr = env.rewriteViaMethod(eq);
  if (!eqr.isConst() || !eqr.getConst<bool>())
  {
    return false;
  }
  cdp.addStep(eq, ProofRule::MACRO_SR_PRED_INTRO, {}, {eq});
  return true;
}

}  // namespace

void getFreeAssumptions(ProofNode* pn, std::vector<Node>& assump)
{
  std::map<Node, std::vector<std::shared_ptr<ProofNode>>> amap;
  std::shared_ptr<ProofNode> spn = std::make_shared<ProofNode>(
      pn->getRule(), pn->getChildren(), pn->getArguments());
  getFreeAssumptionsMap(spn, amap);
  for (const std::pair<const Node, std::vector<std::shared_ptr<ProofNode>>>& p :
       amap)
  {
    assump.push_back(p.first);
  }
}

void getFreeAssumptionsMap(
    std::shared_ptr<ProofNode> pn,
    std::map<Node, std::vector<std::shared_ptr<ProofNode>>>& amap)
{
  // proof should not be cyclic
  std::unordered_set<ProofNode*> visited;
  std::unordered_set<ProofNode*>::iterator it;
  std::vector<std::shared_ptr<ProofNode>> visit;
  std::shared_ptr<ProofNode> cur;
  visit.push_back(pn);
  do
  {
    cur = visit.back();
    visit.pop_back();
    it = visited.find(cur.get());
    const std::vector<Node>& cargs = cur->getArguments();
    if (it == visited.end())
    {
      visited.insert(cur.get());
      ProofRule id = cur->getRule();
      if (id == ProofRule::ASSUME)
      {
        Assert(cargs.size() == 1);
        Node f = cargs[0];
        amap[f].push_back(cur);
      }
      else
      {
        const std::vector<std::shared_ptr<ProofNode>>& cs = cur->getChildren();
        if (id == ProofRule::SCOPE)
        {
          // make a recursive call, which is bound in depth by the number of
          // nested SCOPE (never expected to be more than 1 or 2).
          std::map<Node, std::vector<std::shared_ptr<ProofNode>>> amapTmp;
          expr::getFreeAssumptionsMap(cs[0], amapTmp);
          for (std::pair<const Node, std::vector<std::shared_ptr<ProofNode>>>&
                   a : amapTmp)
          {
            if (std::find(cargs.begin(), cargs.end(), a.first) == cargs.end())
            {
              std::vector<std::shared_ptr<ProofNode>>& pfs = amap[a.first];
              pfs.insert(pfs.end(), a.second.begin(), a.second.end());
            }
          }
          continue;
        }
        // traverse on children
        visit.insert(visit.end(), cs.begin(), cs.end());
      }
    }
  } while (!visit.empty());
}

void getSubproofRule(std::shared_ptr<ProofNode> pn,
                     ProofRule r,
                     std::vector<std::shared_ptr<ProofNode>>& pfs)
{
  std::unordered_set<ProofRule> rs{r};
  getSubproofRules(pn, rs, pfs);
}

void getSubproofRules(std::shared_ptr<ProofNode> pn,
                      std::unordered_set<ProofRule> rs,
                      std::vector<std::shared_ptr<ProofNode>>& pfs)
{
  // proof should not be cyclic
  std::unordered_set<ProofNode*> visited;
  std::unordered_set<ProofNode*>::iterator it;
  std::vector<std::shared_ptr<ProofNode>> visit;
  std::shared_ptr<ProofNode> cur;
  visit.push_back(pn);
  do
  {
    cur = visit.back();
    visit.pop_back();
    it = visited.find(cur.get());
    if (it == visited.end())
    {
      visited.insert(cur.get());
      if (rs.find(cur->getRule()) != rs.end())
      {
        pfs.push_back(cur);
      }
      else
      {
        const std::vector<std::shared_ptr<ProofNode>>& cs = cur->getChildren();
        // traverse on children
        visit.insert(visit.end(), cs.begin(), cs.end());
      }
    }
  } while (!visit.empty());
}

bool containsAssumption(const ProofNode* pn,
                        std::unordered_map<const ProofNode*, bool>& caMap,
                        const std::unordered_set<Node>& allowed)
{
  std::unordered_map<const ProofNode*, bool> visited;
  std::unordered_map<const ProofNode*, bool>::iterator it;
  std::vector<const ProofNode*> visit;
  visit.push_back(pn);
  bool foundAssumption = false;
  const ProofNode* cur;
  while (!visit.empty())
  {
    cur = visit.back();
    visit.pop_back();
    // have we already computed?
    it = caMap.find(cur);
    if (it != caMap.end())
    {
      // if cached, we set found assumption to true if applicable and continue
      if (it->second)
      {
        foundAssumption = true;
      }
      continue;
    }
    it = visited.find(cur);
    if (it == visited.end())
    {
      ProofRule r = cur->getRule();
      if (r == ProofRule::ASSUME)
      {
        bool ret = allowed.find(cur->getArguments()[0]) == allowed.end();
        visited[cur] = ret;
        caMap[cur] = ret;
        // note we do not set foundAssumption to false if ret is false, since
        // we may have already found an assumption in another child
        if (ret)
        {
          foundAssumption = true;
        }
      }
      else if (!foundAssumption)
      {
        // if we haven't found an assumption yet, recurse. Otherwise, we will
        // not bother computing whether this subproof contains an assumption
        // since we know its parent already contains one by another child.
        visited[cur] = false;
        visit.push_back(cur);
        const std::vector<std::shared_ptr<ProofNode>>& children =
            cur->getChildren();
        for (const std::shared_ptr<ProofNode>& cp : children)
        {
          visit.push_back(cp.get());
        }
      }
    }
    else if (!it->second)
    {
      visited[cur] = true;
      // we contain an assumption if we've found an assumption in a child
      caMap[cur] = foundAssumption;
    }
  }
  return caMap[cur];
}
bool containsAssumption(const ProofNode* pn,
                        std::unordered_map<const ProofNode*, bool>& caMap)
{
  std::unordered_set<Node> allowed;
  return containsAssumption(pn, caMap, allowed);
}

bool containsAssumption(const ProofNode* pn)
{
  std::unordered_map<const ProofNode*, bool> caMap;
  std::unordered_set<Node> allowed;
  return containsAssumption(pn, caMap, allowed);
}

bool containsSubproof(ProofNode* pn, ProofNode* pnc)
{
  std::unordered_set<const ProofNode*> visited;
  return containsSubproof(pn, pnc, visited);
}

bool containsSubproof(ProofNode* pn,
                      ProofNode* pnc,
                      std::unordered_set<const ProofNode*>& visited)
{
  std::unordered_map<const ProofNode*, bool>::iterator it;
  std::vector<const ProofNode*> visit;
  visit.push_back(pn);
  const ProofNode* cur;
  while (!visit.empty())
  {
    cur = visit.back();
    visit.pop_back();
    if (visited.find(cur) == visited.end())
    {
      visited.insert(cur);
      if (cur == pnc)
      {
        return true;
      }
      const std::vector<std::shared_ptr<ProofNode>>& children =
          cur->getChildren();
      for (const std::shared_ptr<ProofNode>& cp : children)
      {
        visit.push_back(cp.get());
      }
    }
  }
  return false;
}

ProofRule getCongRule(const Node& n, std::vector<Node>& args)
{
  Kind k = n.getKind();
  ProofRule r = ProofRule::CONG;
  switch (k)
  {
    case Kind::DISTINCT: r = ProofRule::PAIRWISE_CONG; break;
    case Kind::APPLY_UF:
    case Kind::FLOATINGPOINT_LT:
    case Kind::FLOATINGPOINT_LEQ:
    case Kind::FLOATINGPOINT_GT:
    case Kind::FLOATINGPOINT_GEQ:
    case Kind::NULLABLE_LIFT:
    case Kind::STAR_CONTAINS:
    case Kind::APPLY_INDEXED_SYMBOLIC:
      // takes arbitrary but we use CONG
      break;
    case Kind::HO_APPLY:
      // Use HO_CONG, since HO_APPLY is encoded as native function application.
      // This requires no arguments so we return.
      r = ProofRule::HO_CONG;
      break;
    case Kind::APPLY_CONSTRUCTOR:
      // tuples are n-ary, others are fixed
      r = n.getType().isTuple() ? ProofRule::NARY_CONG : ProofRule::CONG;
      break;
    default:
      if (NodeManager::isNAryKind(k))
      {
        // n-ary operators that are not handled as exceptions above use
        // NARY_CONG
        r = ProofRule::NARY_CONG;
      }
      break;
  }
  if (r != ProofRule::HO_CONG)
  {
    args.push_back(n);
  }
  return r;
}

Node proveCong(Env& env,
               CDProof* cdp,
               const Node& n,
               const std::vector<Node>& premises)
{
  std::vector<Node> cpremises = premises;
  std::vector<Node> cargs;
  ProofRule cr = getCongRule(n, cargs);
  cpremises.resize(n.getNumChildren());
  // congruence on closures omit the first argument
  size_t offset = 0;
  if (n.isClosure())
  {
    cpremises.erase(cpremises.begin(), cpremises.begin() + 1);
    offset = 1;
  }
  // add REFL if a premise is not provided
  for (size_t i = 0, npremises = cpremises.size(); i < npremises; i++)
  {
    if (cpremises[i].isNull())
    {
      size_t ii = i + offset;
      Node refl = n[ii].eqNode(n[ii]);
      cdp->addStep(refl, ProofRule::REFL, {}, {n[ii]});
      cpremises[i] = refl;
    }
  }
  ProofChecker* pc = env.getProofNodeManager()->getChecker();
  Node eq = pc->checkDebug(cr, cpremises, cargs);
  if (!eq.isNull())
  {
    cdp->addStep(eq, cr, cpremises, cargs);
  }
  return eq;
}

bool proveEqualityWithRewriteSteps(
    Env& env,
    CDProof& cdp,
    const Node& a,
    const Node& b,
    bool allowPredIntro,
    const EqualityNodeLessCallback& orderChildren)
{
  // the set of equalities we have visited
  std::unordered_set<Node> visited;
  // equalities that have a pending pre-rewrite normalization proof
  std::unordered_set<Node> visitedNorm;
  // the list of equalities to visit
  std::vector<Node> visit;
  visit.push_back(a.eqNode(b));
  while (!visit.empty())
  {
    Node eq = visit.back();
    visit.pop_back();
    if (cdp.hasStep(eq))
    {
      // already proven, skip
      continue;
    }
    const Node& lhs = eq[0];
    const Node& rhs = eq[1];
    if (visited.insert(eq).second)
    {
      // We first check if lhs == rhs is directly provable by refl, aci norm,
      // or arith/bv poly norm.
      if (lhs == rhs)
      {
        cdp.addStep(eq, ProofRule::REFL, {}, {lhs});
        continue;
      }
      if (expr::isACINorm(lhs, rhs))
      {
        cdp.addStep(eq, ProofRule::ACI_NORM, {}, {eq});
        continue;
      }
      TypeNode lhsTn = lhs.getType();
      if (lhsTn == rhs.getType())
      {
        if (lhsTn.isBitVector()
            && theory::arith::PolyNorm::isArithPolyNorm(lhs, rhs))
        {
          cdp.addStep(eq, ProofRule::BV_POLY_NORM, {}, {eq});
          continue;
        }
        if (lhsTn.isRealOrInt()
            && theory::arith::PolyNorm::isArithPolyNorm(lhs, rhs))
        {
          cdp.addStep(eq, ProofRule::ARITH_POLY_NORM, {}, {eq});
          continue;
        }
      }
      // otherwise, we normalize based on AC reasoning and optionally reorder
      // commutative children using the provided ordering, which may allow us
      // to align children before recursing.
      Node an = getOrderedACITerm(lhs, orderChildren);
      Node bn = getOrderedACITerm(rhs, orderChildren);
      if (lhs != an || rhs != bn)
      {
        visitedNorm.insert(eq);
        visit.push_back(eq);
        if (an != bn)
        {
          visit.push_back(an.eqNode(bn));
        }
        continue;
      }
      // if AC reasoning is not available, we attempt to recurse on children
      // and reconstruct via congruence.
      bool childrenMatch = lhs.getKind() == rhs.getKind()
                           && lhs.getNumChildren() == rhs.getNumChildren()
                           && lhs.getNumChildren() > 0;
      // the children must also have the same types, so that the equalities
      // between them are well-typed (e.g. this may fail for applications of
      // different functions)
      for (size_t i = 0, nchild = lhs.getNumChildren();
           childrenMatch && i < nchild;
           i++)
      {
        TypeNode lt = lhs[i].getType();
        TypeNode rt = rhs[i].getType();
        childrenMatch = lt == rt;
      }
      if (!childrenMatch)
      {
        Node eqr = env.rewriteViaMethod(eq);
        if (allowPredIntro && eqr.isConst() && eqr.getConst<bool>())
        {
          cdp.addStep(eq, ProofRule::MACRO_SR_PRED_INTRO, {}, {eq});
          continue;
        }
        return false;
      }
      if (lhs.isClosure() && lhs[0] != rhs[0])
      {
        // closures do not work if their variable lists are different.
        Node eqr = env.rewriteViaMethod(eq);
        if (allowPredIntro && eqr.isConst() && eqr.getConst<bool>())
        {
          cdp.addStep(eq, ProofRule::MACRO_SR_PRED_INTRO, {}, {eq});
          continue;
        }
        return false;
      }
      visit.push_back(eq);
      for (size_t i = lhs.getNumChildren(); i > 0; --i)
      {
        size_t index = i - 1;
        if (lhs[index] != rhs[index])
        {
          visit.push_back(lhs[index].eqNode(rhs[index]));
        }
      }
      continue;
    }
    if (visitedNorm.find(eq) != visitedNorm.end())
    {
      Node an = getOrderedACITerm(lhs, orderChildren);
      Node bn = getOrderedACITerm(rhs, orderChildren);
      // if so, we put together a proof of transitivity
      // ----------------- ACI_NORM                   ---------------- ACI_NORM
      // lhs = sorted(lhs)  sorted(lhs) = sorted(rhs) sorted(rhs)=rhs
      // --------------------------------------------------------------- TRANS
      //             lhs = rhs
      std::vector<Node> transEq;
      if (lhs != an)
      {
        Node aeq = lhs.eqNode(an);
        if (!addOrderedTermStep(env, cdp, aeq))
        {
          return false;
        }
        transEq.push_back(aeq);
      }
      if (an != bn)
      {
        transEq.push_back(an.eqNode(bn));
      }
      if (rhs != bn)
      {
        // prove reverse by ACI_NORM, skips need for SYMM
        Node beq = bn.eqNode(rhs);
        if (!addOrderedTermStep(env, cdp, beq))
        {
          return false;
        }
        transEq.push_back(beq);
      }
      Assert(!transEq.empty());
      if (transEq.size() == 1)
      {
        if (transEq[0] != eq)
        {
          return false;
        }
      }
      else if (!cdp.addStep(eq, ProofRule::TRANS, transEq, {}))
      {
        return false;
      }
      continue;
    }
    // otherwise, we are reconstructing a proof of congruence from proven
    // equalities of children.
    std::vector<Node> premises(lhs.getNumChildren(), Node::null());
    Assert(lhs.getNumChildren() > 0);
    for (size_t i = 0, nchildren = lhs.getNumChildren(); i < nchildren; i++)
    {
      if (lhs[i] == rhs[i])
      {
        continue;
      }
      Node eqi = lhs[i].eqNode(rhs[i]);
      premises[i] = eqi;
    }
    Node eqc = proveCong(env, &cdp, lhs, premises);
    if (eqc != eq)
    {
      Node eqr = env.rewriteViaMethod(eq);
      if (allowPredIntro && eqr.isConst() && eqr.getConst<bool>())
      {
        cdp.addStep(eq, ProofRule::MACRO_SR_PRED_INTRO, {}, {eq});
        continue;
      }
      return false;
    }
  }
  return true;
}

}  // namespace expr
}  // namespace cvc5::internal
