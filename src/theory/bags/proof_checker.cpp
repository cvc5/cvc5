/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of bags proof checker.
 */

#include "theory/bags/proof_checker.h"

#include "expr/bound_var_manager.h"
#include "expr/emptybag.h"
#include "expr/skolem_manager.h"
#include "theory/bags/bags_utils.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace theory {
namespace bags {

BagsProofRuleChecker::BagsProofRuleChecker(NodeManager* nm)
    : ProofRuleChecker(nm)
{
}

void BagsProofRuleChecker::registerTo(ProofChecker* pc)
{
  pc->registerChecker(ProofRule::BAGS_COUNT_NON_NEG, this);
  pc->registerChecker(ProofRule::BAGS_COUNT_DEF, this);
  pc->registerChecker(ProofRule::BAGS_MAKE_SPLIT, this);
  pc->registerChecker(ProofRule::BAGS_EXT, this);
  pc->registerChecker(ProofRule::BAGS_FILTER_UP, this);
  pc->registerChecker(ProofRule::BAGS_FILTER_DOWN, this);
  pc->registerChecker(ProofRule::BAGS_MAP_UP, this);
  pc->registerChecker(ProofRule::BAGS_MAP_UP_INJECTIVE, this);
  pc->registerChecker(ProofRule::BAGS_MAP_DOWN_INJECTIVE, this);
  pc->registerChecker(ProofRule::BAGS_MAP_DOWN, this);
  pc->registerChecker(ProofRule::BAGS_MAP_UP2, this);
  pc->registerChecker(ProofRule::TABLES_PRODUCT_UP, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_EMPTY, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_UP1, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_UP2, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_DOWN, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_PART_COUNT, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_SAME_PROJECTION, this);
  pc->registerChecker(ProofRule::TABLES_GROUP_SAME_PART, this);
}

Node BagsProofRuleChecker::checkInternal(ProofRule id,
                                         const std::vector<Node>& children,
                                         const std::vector<Node>& args)
{
  NodeManager* nm = nodeManager();
  if (id == ProofRule::BAGS_COUNT_NON_NEG)
  {
    // (>= (bag.count e A) 0)
    Assert(children.empty());
    Assert(args.size() == 1);
    if (args[0].getKind() != Kind::BAG_COUNT)
    {
      return Node::null();
    }
    return nm->mkNode(Kind::GEQ, args[0], nm->mkConstInt(Rational(0)));
  }
  else if (id == ProofRule::BAGS_COUNT_DEF)
  {
    // (= (bag.count e t) r), where r is given by BagsUtils::mkCountDef
    Assert(children.empty());
    Assert(args.size() == 1);
    Node def = BagsUtils::mkCountDef(nm, args[0]);
    if (def.isNull())
    {
      return Node::null();
    }
    return args[0].eqNode(def);
  }
  else if (id == ProofRule::BAGS_MAKE_SPLIT)
  {
    Assert(children.empty());
    Assert(args.size() == 1);
    if (args[0].getKind() != Kind::BAG_MAKE)
    {
      return Node::null();
    }
    return BagsUtils::mkBagMakeSplit(nm, args[0]);
  }
  else if (id == ProofRule::BAGS_EXT)
  {
    // (not (= A B)) => (not (= (bag.count k A) (bag.count k B)))
    Assert(children.size() == 1);
    Assert(args.empty());
    Node deq = children[0];
    if (deq.getKind() != Kind::NOT || deq[0].getKind() != Kind::EQUAL
        || !deq[0][0].getType().isBag())
    {
      return Node::null();
    }
    Node a = deq[0][0];
    Node b = deq[0][1];
    SkolemManager* sm = nm->getSkolemManager();
    Node k = sm->mkSkolemFunction(SkolemId::BAGS_DEQ_DIFF, {a, b});
    Node ca = nm->mkNode(Kind::BAG_COUNT, k, a);
    Node cb = nm->mkNode(Kind::BAG_COUNT, k, b);
    return ca.eqNode(cb).notNode();
  }
  // The rules below apply a function f, and do not apply if f is not applied
  // by substitution, see BagsUtils::isSubstitutionBlocked.
  else if (id == ProofRule::BAGS_FILTER_UP)
  {
    Assert(children.empty());
    Assert(args.size() == 1);
    // (bag.count e (bag.filter P A))
    Node count = args[0];
    if (count.getKind() != Kind::BAG_COUNT
        || count[1].getKind() != Kind::BAG_FILTER
        || BagsUtils::isSubstitutionBlocked(nm, count[1][0], {count[0]}))
    {
      return Node::null();
    }
    return BagsUtils::mkFilterUp(nm, count);
  }
  else if (id == ProofRule::BAGS_FILTER_DOWN)
  {
    // (>= (bag.count e (bag.filter P A)) 1) => (and (P e) (= ... ))
    Assert(children.size() == 1);
    Assert(args.empty());
    Node mem = children[0];
    if (mem.getKind() != Kind::GEQ || !mem[1].isConst()
        || mem[1].getConst<Rational>() != Rational(1))
    {
      return Node::null();
    }
    Node count = mem[0];
    if (count.getKind() != Kind::BAG_COUNT
        || count[1].getKind() != Kind::BAG_FILTER
        || BagsUtils::isSubstitutionBlocked(nm, count[1][0], {count[0]}))
    {
      return Node::null();
    }
    return BagsUtils::mkFilterDown(nm, count);
  }
  else if (id == ProofRule::BAGS_MAP_UP)
  {
    Assert(children.empty());
    Assert(args.size() == 2);
    if (args[0].getKind() != Kind::BAG_MAP)
    {
      return Node::null();
    }
    TypeNode elementType = args[0][1].getType().getBagElementType();
    if (args[1].getType() != elementType
        || BagsUtils::isSubstitutionBlocked(nm, args[0][0], {args[1]}))
    {
      return Node::null();
    }
    return BagsUtils::mkMapUp(nm, args[0], args[1]);
  }
  else if (id == ProofRule::BAGS_MAP_UP_INJECTIVE)
  {
    // (= (bag.count x A) (bag.count (f x) (bag.map f A))), given that f is
    // injective
    Assert(children.size() == 1);
    Assert(args.size() == 2);
    if (args[0].getKind() != Kind::BAG_MAP)
    {
      return Node::null();
    }
    TypeNode elementType = args[0][1].getType().getBagElementType();
    // The premise applies f to two variables that f does not contain, which
    // is blocked if the application to x is.
    if (args[1].getType() != elementType
        || BagsUtils::isSubstitutionBlocked(nm, args[0][0], {args[1]}))
    {
      return Node::null();
    }
    Node inj = BagsUtils::mkInjectivity(nm, args[0][0]);
    if (children[0] != inj)
    {
      return Node::null();
    }
    return BagsUtils::mkMapUpInjective(nm, args[0], args[1]);
  }
  else if (id == ProofRule::BAGS_MAP_DOWN_INJECTIVE)
  {
    // (= (bag.count y (bag.map f A)) (ite (= y (f k)) (bag.count k A) 0)),
    // given that f is injective
    Assert(children.size() == 1);
    Assert(args.size() == 2);
    if (args[0].getKind() != Kind::BAG_MAP)
    {
      return Node::null();
    }
    TypeNode elementType = args[0].getType().getBagElementType();
    if (args[1].getType() != elementType)
    {
      return Node::null();
    }
    // the conclusion applies f to the skolem k, see
    // BagsUtils::mkMapDownInjective
    Node k = nm->getSkolemManager()->mkSkolemFunction(
        SkolemId::BAGS_MAP_PREIMAGE_INJECTIVE,
        {args[0][0], args[0][1], args[1]});
    if (BagsUtils::isSubstitutionBlocked(nm, args[0][0], {k}))
    {
      return Node::null();
    }
    Node inj = BagsUtils::mkInjectivity(nm, args[0][0]);
    if (children[0] != inj)
    {
      return Node::null();
    }
    return BagsUtils::mkMapDownInjective(nm, args[0], args[1]);
  }
  else if (id == ProofRule::BAGS_MAP_DOWN)
  {
    // the formula of BagsUtils::mkMapDown for (bag.map f A) and e
    Assert(children.empty());
    Assert(args.size() == 2);
    if (args[0].getKind() != Kind::BAG_MAP)
    {
      return Node::null();
    }
    TypeNode eType = args[1].getType();
    TypeNode rangeType = args[0].getType().getBagElementType();
    if (eType != rangeType)
    {
      return Node::null();
    }
    // the conclusion applies f to (u i), see BagsUtils::mkMapDown
    Node u = nm->getSkolemManager()->mkSkolemFunction(
        SkolemId::BAGS_DISTINCT_ELEMENTS, {args[0][1]});
    Node i = nm->getBoundVarManager()->mkBoundVar(
        BoundVarId::BAGS_FIRST_INDEX, args[0], "i", nm->integerType());
    Node ui = nm->mkNode(Kind::APPLY_UF, u, i);
    if (BagsUtils::isSubstitutionBlocked(nm, args[0][0], {ui}))
    {
      return Node::null();
    }
    Node count = nm->mkNode(Kind::BAG_COUNT, args[1], args[0]);
    return BagsUtils::mkMapDown(nm, args[0], args[1], count);
  }
  else if (id == ProofRule::BAGS_MAP_UP2)
  {
    // the formula of BagsUtils::mkMapUp2 for (bag.map f A), y and x
    Assert(children.empty());
    Assert(args.size() == 3);
    if (args[0].getKind() != Kind::BAG_MAP)
    {
      return Node::null();
    }
    TypeNode yType = args[1].getType();
    TypeNode rangeType = args[0].getType().getBagElementType();
    TypeNode xType = args[2].getType();
    TypeNode domainType = args[0][1].getType().getBagElementType();
    if (yType != rangeType || xType != domainType
        || BagsUtils::isSubstitutionBlocked(nm, args[0][0], {args[2]}))
    {
      return Node::null();
    }
    return BagsUtils::mkMapUp2(nm, args[0], args[1], args[2]);
  }
  else if (id == ProofRule::TABLES_PRODUCT_UP)
  {
    // the formula of BagsUtils::mkProductUp for (table.product A B), x and y
    Assert(children.empty());
    Assert(args.size() == 3);
    if (args[0].getKind() != Kind::TABLE_PRODUCT)
    {
      return Node::null();
    }
    TypeNode xType = args[1].getType();
    TypeNode aType = args[0][0].getType().getBagElementType();
    TypeNode yType = args[2].getType();
    TypeNode bType = args[0][1].getType().getBagElementType();
    if (xType != aType || yType != bType)
    {
      return Node::null();
    }
    return BagsUtils::mkProductUp(nm, args[0], args[1], args[2]);
  }
  else if (id == ProofRule::TABLES_GROUP_EMPTY
           || id == ProofRule::TABLES_GROUP_UP1
           || id == ProofRule::TABLES_GROUP_UP2)
  {
    // the premise determines x, and the argument g = (table.group A)
    Assert(children.size() == 1);
    Assert(args.size() == 1);
    Node g = args[0];
    if (g.getKind() != Kind::TABLE_GROUP)
    {
      return Node::null();
    }
    Node A = g[0];
    Node prem = children[0];
    if (id == ProofRule::TABLES_GROUP_EMPTY)
    {
      // (= A (as bag.empty (Table T)))
      Node empty = nm->mkConst(EmptyBag(A.getType()));
      if (prem != A.eqNode(empty))
      {
        return Node::null();
      }
      return BagsUtils::mkGroupEmpty(nm, g);
    }
    // (>= (bag.count x A) 1) or (= (bag.count x A) 0)
    Kind k = id == ProofRule::TABLES_GROUP_UP1 ? Kind::GEQ : Kind::EQUAL;
    if (prem.getKind() != k || prem[0].getKind() != Kind::BAG_COUNT
        || prem[0][1] != A)
    {
      return Node::null();
    }
    Node x = prem[0][0];
    if (id == ProofRule::TABLES_GROUP_UP1)
    {
      if (prem != BagsUtils::mkMember(nm, x, A))
      {
        return Node::null();
      }
      return BagsUtils::mkGroupUp1(nm, g, x);
    }
    Node count = prem[0];
    if (prem != count.eqNode(nm->mkConstInt(Rational(0))))
    {
      return Node::null();
    }
    return BagsUtils::mkGroupUp2(nm, g, x);
  }
  else if (id == ProofRule::TABLES_GROUP_DOWN
           || id == ProofRule::TABLES_GROUP_PART_COUNT
           || id == ProofRule::TABLES_GROUP_SAME_PROJECTION
           || id == ProofRule::TABLES_GROUP_SAME_PART)
  {
    // The first premise is (>= (bag.count B g) 1), for g = (table.group A).
    // The others determine the elements x and y.
    Assert(args.empty());
    if (children.empty() || children[0].getKind() != Kind::GEQ
        || children[0][0].getKind() != Kind::BAG_COUNT
        || children[0][0][1].getKind() != Kind::TABLE_GROUP)
    {
      return Node::null();
    }
    Node B = children[0][0][0];
    Node g = children[0][0][1];
    Node A = g[0];
    // the expected premises, which use x = children[1][0][0] and
    // y = children[2][0][0] when they exist
    std::vector<Node> prems;
    prems.push_back(BagsUtils::mkMember(nm, B, g));
    Node x, y;
    if (id == ProofRule::TABLES_GROUP_PART_COUNT)
    {
      Node empty = nm->mkConst(EmptyBag(A.getType()));
      Node isEmpty = A.eqNode(empty);
      prems.push_back(isEmpty.notNode());
    }
    else
    {
      if (children.size() < 2 || children[1].getKind() != Kind::GEQ
          || children[1][0].getKind() != Kind::BAG_COUNT)
      {
        return Node::null();
      }
      x = children[1][0][0];
      prems.push_back(BagsUtils::mkMember(nm, x, B));
    }
    if (id == ProofRule::TABLES_GROUP_SAME_PROJECTION
        || id == ProofRule::TABLES_GROUP_SAME_PART)
    {
      if (children.size() < 3 || children[2].getKind() != Kind::GEQ
          || children[2][0].getKind() != Kind::BAG_COUNT)
      {
        return Node::null();
      }
      y = children[2][0][0];
      // y is in B for the same projection, and in A for the same part
      Node yBag = id == ProofRule::TABLES_GROUP_SAME_PROJECTION ? B : A;
      prems.push_back(BagsUtils::mkMember(nm, y, yBag));
      Node same = x.eqNode(y);
      prems.push_back(same.notNode());
      if (id == ProofRule::TABLES_GROUP_SAME_PART)
      {
        Node projX = BagsUtils::mkGroupProjection(g, x);
        Node projY = BagsUtils::mkGroupProjection(g, y);
        prems.push_back(projX.eqNode(projY));
      }
    }
    if (children != prems)
    {
      return Node::null();
    }
    switch (id)
    {
      case ProofRule::TABLES_GROUP_DOWN:
        return BagsUtils::mkGroupDown(nm, g, B, x);
      case ProofRule::TABLES_GROUP_PART_COUNT:
        return BagsUtils::mkGroupPartCount(nm, g, B);
      case ProofRule::TABLES_GROUP_SAME_PROJECTION:
        return BagsUtils::mkGroupSameProjection(nm, g, B, x, y);
      default: return BagsUtils::mkGroupSamePart(nm, g, B, x, y);
    }
  }
  // no rule
  return Node::null();
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal
