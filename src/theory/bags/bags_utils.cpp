/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Utility functions for bags.
 */
#include "bags_utils.h"

#include "expr/bound_var_manager.h"
#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/elim_shadow_converter.h"
#include "expr/emptybag.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "smt/logic_exception.h"
#include "theory/bags/bag_reduction.h"
#include "theory/datatypes/project_op.h"
#include "theory/datatypes/tuple_utils.h"
#include "theory/quantifiers/fmf/bounded_integers.h"
#include "theory/rewriter.h"
#include "theory/sets/normal_form.h"
#include "theory/type_enumerator.h"
#include "theory/uf/equality_engine.h"
#include "theory/uf/function_const.h"
#include "util/rational.h"

using namespace cvc5::internal::kind;
using namespace cvc5::internal::theory::datatypes;

namespace cvc5::internal {
namespace theory {
namespace bags {

Node BagsUtils::computeDisjointUnion(TypeNode bagType,
                                     const std::vector<Node>& bags)
{
  NodeManager* nm = bagType.getNodeManager();
  if (bags.empty())
  {
    return nm->mkConst(EmptyBag(bagType));
  }
  if (bags.size() == 1)
  {
    return bags[0];
  }
  Node unionDisjoint = bags[0];
  for (size_t i = 1; i < bags.size(); i++)
  {
    if (bags[i].getKind() == Kind::BAG_EMPTY)
    {
      continue;
    }
    unionDisjoint =
        nm->mkNode(Kind::BAG_UNION_DISJOINT, unionDisjoint, bags[i]);
  }
  return unionDisjoint;
}

bool BagsUtils::isConstant(TNode n)
{
  if (n.getKind() == Kind::BAG_EMPTY)
  {
    // empty bags are already normalized
    return true;
  }
  if (n.getKind() == Kind::BAG_MAKE)
  {
    // see the implementation in MkBagTypeRule::computeIsConst
    return n.isConst();
  }
  if (n.getKind() == Kind::BAG_UNION_DISJOINT)
  {
    if (!(n[0].getKind() == Kind::BAG_MAKE && n[0].isConst()))
    {
      // the first child is not a constant
      return false;
    }
    // store the previous element to check the ordering of elements
    Node previousElement = n[0][0];
    Node current = n[1];
    while (current.getKind() == Kind::BAG_UNION_DISJOINT)
    {
      if (!(current[0].getKind() == Kind::BAG_MAKE && current[0].isConst()))
      {
        // the current element is not a constant
        return false;
      }
      if (previousElement >= current[0][0])
      {
        // the ordering is violated
        return false;
      }
      previousElement = current[0][0];
      current = current[1];
    }
    // check last element
    if (!(current.getKind() == Kind::BAG_MAKE && current.isConst()))
    {
      // the last element is not a constant
      return false;
    }
    if (previousElement >= current[0])
    {
      // the ordering is violated
      return false;
    }
    return true;
  }

  // only nodes with kinds EMPTY_BAG, BAG_MAKE, and BAG_UNION_DISJOINT can be
  // constants
  return false;
}

bool BagsUtils::areChildrenConstants(TNode n)
{
  return std::all_of(n.begin(), n.end(), [](Node c) { return c.isConst(); });
}

Node BagsUtils::evaluate(Rewriter* rewriter, TNode n)
{
  Assert(areChildrenConstants(n));
  if (n.isConst())
  {
    // a constant node is already in a normal form
    return n;
  }
  switch (n.getKind())
  {
    case Kind::BAG_MAKE: return evaluateMakeBag(n);
    case Kind::BAG_COUNT: return evaluateBagCount(n);
    case Kind::BAG_SETOF: return evaluateSetof(n);
    case Kind::BAG_UNION_DISJOINT: return evaluateUnionDisjoint(n);
    case Kind::BAG_UNION_MAX: return evaluateUnionMax(n);
    case Kind::BAG_INTER_MIN: return evaluateIntersectionMin(n);
    case Kind::BAG_DIFFERENCE_SUBTRACT: return evaluateDifferenceSubtract(n);
    case Kind::BAG_DIFFERENCE_REMOVE: return evaluateDifferenceRemove(n);
    case Kind::BAG_CARD: return evaluateCard(n);
    case Kind::BAG_MAP: return evaluateBagMap(n);
    case Kind::BAG_FILTER: return evaluateBagFilter(n);
    case Kind::BAG_ALL: return evaluateBagAll(n);
    case Kind::BAG_SOME: return evaluateBagSome(n);
    case Kind::BAG_FOLD: return evaluateBagFold(n);
    case Kind::BAG_PARTITION: return evaluateBagPartition(rewriter, n);
    case Kind::TABLE_AGGREGATE: return evaluateTableAggregate(n);
    case Kind::TABLE_PRODUCT: return evaluateProduct(n);
    case Kind::TABLE_JOIN: return evaluateJoin(rewriter, n);
    case Kind::TABLE_GROUP: return evaluateGroup(n);
    case Kind::TABLE_PROJECT: return evaluateTableProject(n);
    default: break;
  }
  Unhandled() << "Unexpected bag kind '" << n.getKind() << "' in node " << n
              << std::endl;
}

template <typename T1, typename T2, typename T3, typename T4, typename T5>
Node BagsUtils::evaluateBinaryOperation(const TNode& n,
                                        T1&& equal,
                                        T2&& less,
                                        T3&& greaterOrEqual,
                                        T4&& remainderOfA,
                                        T5&& remainderOfB)
{
  std::map<Node, Rational> elementsA = getBagElements(n[0]);
  std::map<Node, Rational> elementsB = getBagElements(n[1]);
  std::map<Node, Rational> elements;

  std::map<Node, Rational>::const_iterator itA = elementsA.begin();
  std::map<Node, Rational>::const_iterator itB = elementsB.begin();

  Trace("bags-evaluate") << "[NormalForm::evaluateBinaryOperation "
                         << n.getKind() << "] " << std::endl
                         << "elements A: " << elementsA << std::endl
                         << "elements B: " << elementsB << std::endl;

  while (itA != elementsA.end() && itB != elementsB.end())
  {
    if (itA->first == itB->first)
    {
      equal(elements, itA, itB);
      itA++;
      itB++;
    }
    else if (itA->first < itB->first)
    {
      less(elements, itA, itB);
      itA++;
    }
    else
    {
      greaterOrEqual(elements, itA, itB);
      itB++;
    }
  }

  // handle the remaining elements from A
  remainderOfA(elements, elementsA, itA);
  // handle the remaining elements from B
  remainderOfB(elements, elementsB, itB);

  Trace("bags-evaluate") << "elements: " << elements << std::endl;
  Node bag = constructConstantBagFromElements(n.getType(), elements);
  Trace("bags-evaluate") << "bag: " << bag << std::endl;
  return bag;
}

std::map<Node, Rational> BagsUtils::getBagElements(TNode n)
{
  std::map<Node, Rational> elements;
  if (n.getKind() == Kind::BAG_EMPTY)
  {
    return elements;
  }
  while (n.getKind() == Kind::BAG_UNION_DISJOINT)
  {
    Assert(n[0].getKind() == Kind::BAG_MAKE);
    Node element = n[0][0];
    Rational count = n[0][1].getConst<Rational>();
    elements[element] = count;
    n = n[1];
  }
  Assert(n.getKind() == Kind::BAG_MAKE);
  Node lastElement = n[0];
  Rational lastCount = n[1].getConst<Rational>();
  elements[lastElement] = lastCount;
  return elements;
}

Node BagsUtils::constructConstantBagFromElements(
    TypeNode t, const std::map<Node, Rational>& elements)
{
  Assert(t.isBag());
  NodeManager* nm = t.getNodeManager();
  if (elements.empty())
  {
    return nm->mkConst(EmptyBag(t));
  }
  TypeNode elementType = t.getBagElementType();
  std::map<Node, Rational>::const_reverse_iterator it = elements.rbegin();
  Node bag = nm->mkNode(Kind::BAG_MAKE, it->first, nm->mkConstInt(it->second));
  while (++it != elements.rend())
  {
    Node n = nm->mkNode(Kind::BAG_MAKE, it->first, nm->mkConstInt(it->second));
    bag = nm->mkNode(Kind::BAG_UNION_DISJOINT, n, bag);
  }
  return bag;
}

Node BagsUtils::constructBagFromElements(TypeNode t,
                                         const std::map<Node, Node>& elements)
{
  Assert(t.isBag());
  NodeManager* nm = t.getNodeManager();
  if (elements.empty())
  {
    return nm->mkConst(EmptyBag(t));
  }
  TypeNode elementType = t.getBagElementType();
  std::map<Node, Node>::const_reverse_iterator it = elements.rbegin();
  Node bag = nm->mkNode(Kind::BAG_MAKE, it->first, it->second);
  while (++it != elements.rend())
  {
    Node n = nm->mkNode(Kind::BAG_MAKE, it->first, it->second);
    bag = nm->mkNode(Kind::BAG_UNION_DISJOINT, n, bag);
  }
  return bag;
}

Node BagsUtils::evaluateMakeBag(TNode n)
{
  // the case where n is const should be handled earlier.
  // here we handle the case where the multiplicity is zero or negative
  Assert(n.getKind() == Kind::BAG_MAKE && !n.isConst()
         && n[1].getConst<Rational>().sgn() < 1);
  Node emptybag = n.getNodeManager()->mkConst(EmptyBag(n.getType()));
  return emptybag;
}

Node BagsUtils::evaluateBagCount(TNode n)
{
  Assert(n.getKind() == Kind::BAG_COUNT);
  // Examples
  // --------
  // - (bag.count "x" (as bag.empty (Bag String))) = 0
  // - (bag.count "x" (bag "y" 5)) = 0
  // - (bag.count "x" (bag "x" 4)) = 4
  // - (bag.count "x" (bag.union_disjoint (bag "x" 4) (bag "y" 5)) = 4
  // - (bag.count "x" (bag.union_disjoint (bag "y" 5) (bag "z" 5)) = 0

  std::map<Node, Rational> elements = getBagElements(n[1]);
  std::map<Node, Rational>::iterator it = elements.find(n[0]);

  NodeManager* nm = n.getNodeManager();
  if (it != elements.end())
  {
    Node count = nm->mkConstInt(it->second);
    return count;
  }
  return nm->mkConstInt(Rational(0));
}

Node BagsUtils::evaluateSetof(TNode n)
{
  Assert(n.getKind() == Kind::BAG_SETOF);

  // Examples
  // --------
  //  - (bag.setof (as bag.empty (Bag String))) = (as bag.empty (Bag
  //  String))
  //  - (bag.setof (bag "x" 4)) = (bag "x" 1)
  //  - (bag.setof (bag.disjoint_union (bag "x" 3) (bag "y" 5)) =
  //     (bag.disjoint_union (bag "x" 1) (bag "y" 1)

  std::map<Node, Rational> oldElements = getBagElements(n[0]);
  // copy elements from the old bag
  std::map<Node, Rational> newElements(oldElements);
  Rational one = Rational(1);
  std::map<Node, Rational>::iterator it;
  for (it = newElements.begin(); it != newElements.end(); it++)
  {
    it->second = one;
  }
  Node bag = constructConstantBagFromElements(n[0].getType(), newElements);
  return bag;
}

Node BagsUtils::evaluateUnionDisjoint(TNode n)
{
  Assert(n.getKind() == Kind::BAG_UNION_DISJOINT);
  // Example
  // -------
  // input: (bag.union_disjoint A B)
  //    where A = (bag.union_disjoint (bag "x" 4) (bag "z" 2)))
  //          B = (bag.union_disjoint (bag "x" 3) (bag "y" 1)))
  // output:
  //    (bag.union_disjoint A B)
  //        where A = (bag "x" 7)
  //              B = (bag.union_disjoint (bag "y" 1) (bag "z" 2)))

  auto equal = [](std::map<Node, Rational>& elements,
                  std::map<Node, Rational>::const_iterator& itA,
                  std::map<Node, Rational>::const_iterator& itB) {
    // compute the sum of the multiplicities
    elements[itA->first] = itA->second + itB->second;
  };

  auto less = [](std::map<Node, Rational>& elements,
                 std::map<Node, Rational>::const_iterator& itA,
                 CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
    // add the element to the result
    elements[itA->first] = itA->second;
  };

  auto greaterOrEqual =
      [](std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
         std::map<Node, Rational>::const_iterator& itB) {
        // add the element to the result
        elements[itB->first] = itB->second;
      };

  auto remainderOfA = [](std::map<Node, Rational>& elements,
                         std::map<Node, Rational>& elementsA,
                         std::map<Node, Rational>::const_iterator& itA) {
    // append the remainder of A
    while (itA != elementsA.end())
    {
      elements[itA->first] = itA->second;
      itA++;
    }
  };

  auto remainderOfB = [](std::map<Node, Rational>& elements,
                         std::map<Node, Rational>& elementsB,
                         std::map<Node, Rational>::const_iterator& itB) {
    // append the remainder of B
    while (itB != elementsB.end())
    {
      elements[itB->first] = itB->second;
      itB++;
    }
  };

  return evaluateBinaryOperation(
      n, equal, less, greaterOrEqual, remainderOfA, remainderOfB);
}

Node BagsUtils::evaluateUnionMax(TNode n)
{
  Assert(n.getKind() == Kind::BAG_UNION_MAX);
  // Example
  // -------
  // input: (bag.union_max A B)
  //    where A = (bag.union_disjoint (bag "x" 4) (bag "z" 2)))
  //          B = (bag.union_disjoint (bag "x" 3) (bag "y" 1)))
  // output:
  //    (bag.union_disjoint A B)
  //        where A = (bag "x" 4)
  //              B = (bag.union_disjoint (bag "y" 1) (bag "z" 2)))

  auto equal = [](std::map<Node, Rational>& elements,
                  std::map<Node, Rational>::const_iterator& itA,
                  std::map<Node, Rational>::const_iterator& itB) {
    // compute the maximum multiplicity
    elements[itA->first] = std::max(itA->second, itB->second);
  };

  auto less = [](std::map<Node, Rational>& elements,
                 std::map<Node, Rational>::const_iterator& itA,
                 CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
    // add to the result
    elements[itA->first] = itA->second;
  };

  auto greaterOrEqual =
      [](std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
         std::map<Node, Rational>::const_iterator& itB) {
        // add to the result
        elements[itB->first] = itB->second;
      };

  auto remainderOfA = [](std::map<Node, Rational>& elements,
                         std::map<Node, Rational>& elementsA,
                         std::map<Node, Rational>::const_iterator& itA) {
    // append the remainder of A
    while (itA != elementsA.end())
    {
      elements[itA->first] = itA->second;
      itA++;
    }
  };

  auto remainderOfB = [](std::map<Node, Rational>& elements,
                         std::map<Node, Rational>& elementsB,
                         std::map<Node, Rational>::const_iterator& itB) {
    // append the remainder of B
    while (itB != elementsB.end())
    {
      elements[itB->first] = itB->second;
      itB++;
    }
  };

  return evaluateBinaryOperation(
      n, equal, less, greaterOrEqual, remainderOfA, remainderOfB);
}

Node BagsUtils::evaluateIntersectionMin(TNode n)
{
  Assert(n.getKind() == Kind::BAG_INTER_MIN);
  // Example
  // -------
  // input: (bag.inter_min A B)
  //    where A = (bag.union_disjoint (bag "x" 4) (bag "z" 2)))
  //          B = (bag.union_disjoint (bag "x" 3) (bag "y" 1)))
  // output:
  //        (bag "x" 3)

  auto equal = [](std::map<Node, Rational>& elements,
                  std::map<Node, Rational>::const_iterator& itA,
                  std::map<Node, Rational>::const_iterator& itB) {
    // compute the minimum multiplicity
    elements[itA->first] = std::min(itA->second, itB->second);
  };

  auto less = [](CVC5_UNUSED std::map<Node, Rational>& elements,
                 CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
                 CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
    // do nothing
  };

  auto greaterOrEqual =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
        // do nothing
      };

  auto remainderOfA =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>& elementsA,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA) {
        // do nothing
      };

  auto remainderOfB =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>& elementsB,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
        // do nothing
      };

  return evaluateBinaryOperation(
      n, equal, less, greaterOrEqual, remainderOfA, remainderOfB);
}

Node BagsUtils::evaluateDifferenceSubtract(TNode n)
{
  Assert(n.getKind() == Kind::BAG_DIFFERENCE_SUBTRACT);
  // Example
  // -------
  // input: (bag.difference_subtract A B)
  //    where A = (bag.union_disjoint (bag "x" 4) (bag "z" 2)))
  //          B = (bag.union_disjoint (bag "x" 3) (bag "y" 1)))
  // output:
  //    (bag.union_disjoint (bag "x" 1) (bag "z" 2))

  auto equal = [](std::map<Node, Rational>& elements,
                  std::map<Node, Rational>::const_iterator& itA,
                  std::map<Node, Rational>::const_iterator& itB) {
    // subtract the multiplicities
    elements[itA->first] = itA->second - itB->second;
  };

  auto less = [](std::map<Node, Rational>& elements,
                 std::map<Node, Rational>::const_iterator& itA,
                 CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
    // itA->first is not in B, so we add it to the difference subtract
    elements[itA->first] = itA->second;
  };

  auto greaterOrEqual =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
        // itB->first is not in A, so we just skip it
      };

  auto remainderOfA = [](std::map<Node, Rational>& elements,
                         std::map<Node, Rational>& elementsA,
                         std::map<Node, Rational>::const_iterator& itA) {
    // append the remainder of A
    while (itA != elementsA.end())
    {
      elements[itA->first] = itA->second;
      itA++;
    }
  };

  auto remainderOfB =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>& elementsB,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
        // do nothing
      };

  return evaluateBinaryOperation(
      n, equal, less, greaterOrEqual, remainderOfA, remainderOfB);
}

Node BagsUtils::evaluateDifferenceRemove(TNode n)
{
  Assert(n.getKind() == Kind::BAG_DIFFERENCE_REMOVE);
  // Example
  // -------
  // input: (bag.difference_remove A B)
  //    where A = (bag.union_disjoint (bag "x" 4) (bag "z" 2)))
  //          B = (bag.union_disjoint (bag "x" 3) (bag "y" 1)))
  // output:
  //    (bag "z" 2)

  auto equal = [](CVC5_UNUSED std::map<Node, Rational>& elements,
                  CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
                  CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
    // skip the shared element by doing nothing
  };

  auto less = [](std::map<Node, Rational>& elements,
                 std::map<Node, Rational>::const_iterator& itA,
                 CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
    // itA->first is not in B, so we add it to the difference remove
    elements[itA->first] = itA->second;
  };

  auto greaterOrEqual =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itA,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
        // itB->first is not in A, so we just skip it
      };

  auto remainderOfA = [](std::map<Node, Rational>& elements,
                         std::map<Node, Rational>& elementsA,
                         std::map<Node, Rational>::const_iterator& itA) {
    // append the remainder of A
    while (itA != elementsA.end())
    {
      elements[itA->first] = itA->second;
      itA++;
    }
  };

  auto remainderOfB =
      [](CVC5_UNUSED std::map<Node, Rational>& elements,
         CVC5_UNUSED std::map<Node, Rational>& elementsB,
         CVC5_UNUSED std::map<Node, Rational>::const_iterator& itB) {
        // do nothing
      };

  return evaluateBinaryOperation(
      n, equal, less, greaterOrEqual, remainderOfA, remainderOfB);
}

Node BagsUtils::evaluateChoose(TNode n)
{
  Assert(n.getKind() == Kind::BAG_CHOOSE);
  // Examples
  // --------
  // - (bag.choose (bag "x" 4)) = "x"

  if (n[0].getKind() == Kind::BAG_MAKE)
  {
    return n[0][0];
  }
  throw LogicException("BAG_CHOOSE_TOTAL is not supported yet");
}

Node BagsUtils::evaluateCard(TNode n)
{
  Assert(n.getKind() == Kind::BAG_CARD);
  // Examples
  // --------
  //  - (card (as bag.empty (Bag String))) = 0
  //  - (bag.choose (bag "x" 4)) = 4
  //  - (bag.choose (bag.union_disjoint (bag "x" 4) (bag "y" 1))) = 5

  std::map<Node, Rational> elements = getBagElements(n[0]);
  Rational sum(0);
  for (std::pair<Node, Rational> element : elements)
  {
    sum += element.second;
  }

  NodeManager* nm = n.getNodeManager();
  Node sumNode = nm->mkConstInt(sum);
  return sumNode;
}

Node BagsUtils::evaluateBagMap(TNode n)
{
  Assert(n.getKind() == Kind::BAG_MAP);

  // Examples
  // --------
  // - (bag.map ((lambda ((x String)) "z")
  //            (bag.union_disjoint (bag "a" 2) (bag "b" 3)) =
  //     (bag.union_disjoint
  //       (bag ((lambda ((x String)) "z") "a") 2)
  //       (bag ((lambda ((x String)) "z") "b") 3)) =
  //     (bag "z" 5)

  std::map<Node, Rational> elements = BagsUtils::getBagElements(n[1]);
  std::map<Node, Rational> mappedElements;
  std::map<Node, Rational>::iterator it = elements.begin();
  NodeManager* nm = n.getNodeManager();
  while (it != elements.end())
  {
    Node mappedElement = nm->mkNode(Kind::APPLY_UF, n[0], it->first);
    mappedElements[mappedElement] = it->second;
    ++it;
  }
  TypeNode t = nm->mkBagType(n[0].getType().getRangeType());
  Node ret = BagsUtils::constructConstantBagFromElements(t, mappedElements);
  return ret;
}

Node BagsUtils::evaluateBagFilter(TNode n)
{
  Assert(n.getKind() == Kind::BAG_FILTER);

  // - (bag.filter p (as bag.empty (Bag T)) = (as bag.empty (Bag T))
  // - (bag.filter p (bag.union_disjoint (bag "a" 3) (bag "b" 2))) =
  //   (bag.union_disjoint
  //     (ite (p "a") (bag "a" 3) (as bag.empty (Bag T)))
  //     (ite (p "b") (bag "b" 2) (as bag.empty (Bag T)))

  Node P = n[0];
  Node A = n[1];
  TypeNode bagType = A.getType();
  NodeManager* nm = n.getNodeManager();
  Node empty = nm->mkConst(EmptyBag(bagType));

  std::map<Node, Rational> elements = getBagElements(n[1]);
  std::vector<Node> bags;

  for (const auto& [e, count] : elements)
  {
    Node multiplicity = nm->mkConstInt(count);
    Node bag = nm->mkNode(Kind::BAG_MAKE, e, multiplicity);
    Node pOfe = nm->mkNode(Kind::APPLY_UF, P, e);
    Node ite = nm->mkNode(Kind::ITE, pOfe, bag, empty);
    bags.push_back(ite);
  }
  Node ret = computeDisjointUnion(bagType, bags);
  return ret;
}

Node BagsUtils::evaluateBagAll(TNode n)
{
  Assert(n.getKind() == Kind::BAG_ALL);
  // (bag.all p (bag.union_disjoint (bag 1 2) (bag 3 1)))
  // = (= (bag.filter p (bag.union_disjoint (bag 1 2) (bag 3 1)))
  //      (bag.union_disjoint (bag 1 2) (bag 3 1)))
  NodeManager* nm = n.getNodeManager();
  Node filter = nm->mkNode(Kind::BAG_FILTER, n[0], n[1]);
  return filter.eqNode(n[1]);
}

Node BagsUtils::evaluateBagSome(TNode n)
{
  Assert(n.getKind() == Kind::BAG_SOME);
  // (bag.some p (bag.union_disjoint (bag 1 2) (bag 3 1)))
  // = (not (= (bag.filter p (bag.union_disjoint (bag 1 2) (bag 3 1)))
  //           (as bag.empty (Bag Int))))
  NodeManager* nm = n.getNodeManager();
  Node filter = nm->mkNode(Kind::BAG_FILTER, n[0], n[1]);
  Node empty = nm->mkConst(EmptyBag(n[1].getType()));
  return filter.eqNode(empty).notNode();
}

Node BagsUtils::evaluateBagFold(TNode n)
{
  Assert(n.getKind() == Kind::BAG_FOLD);

  // Examples
  // --------
  // minimum string
  // - (bag.fold
  //     ((lambda ((x String) (y String)) (ite (str.< x y) x y))
  //     ""
  //     (bag.union_disjoint (bag "a" 2) (bag "b" 3))
  //   = "a"

  Node f = n[0];    // combining function
  Node ret = n[1];  // initial value
  Node A = n[2];    // bag
  std::map<Node, Rational> elements = BagsUtils::getBagElements(A);

  std::map<Node, Rational>::iterator it = elements.begin();
  while (it != elements.end())
  {
    // apply the combination function n times, where n is the multiplicity
    Rational count = it->second;
    Assert(count.sgn() >= 0) << "negative multiplicity" << std::endl;
    while (!count.isZero())
    {
      ret = NodeManager::mkNode(Kind::APPLY_UF, f, it->first, ret);
      count = count - 1;
    }
    ++it;
  }
  return ret;
}

Node BagsUtils::evaluateBagPartition(Rewriter* rewriter, TNode n)
{
  Assert(n.getKind() == Kind::BAG_PARTITION);
  NodeManager* nm = n.getNodeManager();

  // Examples
  // --------
  // minimum string
  // - (bag.partition
  //     ((lambda ((x Int) (y Int)) (= 0 (+ x y)))
  //     (bag.union_disjoint
  //       (bag 1 20) (bag (- 1) 50)
  //       (bag 2 30) (bag (- 2) 60)
  //       (bag 3 40) (bag (- 3) 70)
  //       (bag 4 100)))
  //   = (bag.union_disjoint
  //       (bag (bag 4 100) 1)
  //       (bag (bag.union_disjoint (bag 1 20) (bag (- 1) 50)) 1)
  //       (bag (bag.union_disjoint (bag 2 30) (bag (- 2) 60)) 1)
  //       (bag (bag.union_disjoint (bag 3 40) (bag (- 3) 70)) 1)))

  Node r = n[0];  // equivalence relation
  Node A = n[1];  // bag
  TypeNode bagType = A.getType();
  TypeNode partitionType = n.getType();
  std::map<Node, Rational> elements = BagsUtils::getBagElements(A);
  Trace("bags-partition") << "elements: " << elements << std::endl;
  // a simple map from elements to equivalent classes with this invariant:
  // each key element must appear exactly once in one of the values.
  std::map<Node, std::set<Node>> sets;
  std::set<Node> emptyClass;
  for (const auto& pair : elements)
  {
    // initially each singleton element is an equivalence class
    sets[pair.first] = {pair.first};
  }
  for (std::map<Node, Rational>::iterator i = elements.begin();
       i != elements.end();
       ++i)
  {
    if (sets[i->first].empty())
    {
      // skip this element since its equivalent class has already been processed
      continue;
    }
    std::map<Node, Rational>::iterator j = i;
    ++j;
    while (j != elements.end())
    {
      Node sameClass =
          NodeManager::mkNode(Kind::APPLY_UF, r, i->first, j->first);
      sameClass = rewriter->rewrite(sameClass);
      if (!sameClass.isConst())
      {
        // we can not pursue further, so we return n itself
        return n;
      }
      if (sameClass.getConst<bool>())
      {
        // add element j to the equivalent class
        sets[i->first].insert(j->first);
        // mark the equivalent class of j as processed
        sets[j->first] = emptyClass;
      }
      ++j;
    }
  }

  // construct the partition parts
  std::map<Node, Rational> parts;
  for (std::pair<Node, std::set<Node>> pair : sets)
  {
    const std::set<Node>& eqc = pair.second;
    if (eqc.empty())
    {
      continue;
    }
    std::vector<Node> bags;
    for (const Node& node : eqc)
    {
      Node bag =
          nm->mkNode(Kind::BAG_MAKE, node, nm->mkConstInt(elements[node]));
      bags.push_back(bag);
    }
    Node part = computeDisjointUnion(bagType, bags);
    // each part in the partitions has multiplicity one
    parts[part] = Rational(1);
  }
  Node ret = constructConstantBagFromElements(partitionType, parts);
  Trace("bags-partition") << "ret: " << ret << std::endl;
  return ret;
}

Node BagsUtils::evaluateTableAggregate(TNode n)
{
  Assert(n.getKind() == Kind::TABLE_AGGREGATE);
  if (!(n[1].isConst() && n[2].isConst()))
  {
    // we can't proceed further.
    return n;
  }

  Node reduction = BagReduction::reduceAggregateOperator(n);
  return reduction;
}

Node BagsUtils::constructProductTuple(TNode n, TNode e1, TNode e2)
{
  Assert(n.getKind() == Kind::TABLE_PRODUCT || n.getKind() == Kind::TABLE_JOIN);
  Node A = n[0];
  Node B = n[1];
  TypeNode typeA = A.getType().getBagElementType();
  TypeNode typeB = B.getType().getBagElementType();
  Assert(e1.getType() == typeA);
  Assert(e2.getType() == typeB);

  TypeNode productTupleType = n.getType().getBagElementType();
  Node tuple = TupleUtils::concatTuples(productTupleType, e1, e2);
  return tuple;
}

Node BagsUtils::evaluateProduct(TNode n)
{
  Assert(n.getKind() == Kind::TABLE_PRODUCT);

  // Examples
  // --------
  //
  // - (table.product (bag (tuple "a") 4) (bag (tuple true) 5)) =
  //     (bag (tuple "a" true) 20

  Node A = n[0];
  Node B = n[1];

  std::map<Node, Rational> elementsA = BagsUtils::getBagElements(A);
  std::map<Node, Rational> elementsB = BagsUtils::getBagElements(B);

  std::map<Node, Rational> elements;

  for (const auto& [a, countA] : elementsA)
  {
    for (const auto& [b, countB] : elementsB)
    {
      Node element = constructProductTuple(n, a, b);
      elements[element] = countA * countB;
    }
  }

  Node ret = BagsUtils::constructConstantBagFromElements(n.getType(), elements);
  return ret;
}

Node BagsUtils::evaluateJoin(Rewriter* rewriter, TNode n)
{
  Assert(n.getKind() == Kind::TABLE_JOIN);

  Node A = n[0];
  Node B = n[1];
  auto [aIndices, bIndices] = splitTableJoinIndices(n);

  std::map<Node, Rational> elementsA = BagsUtils::getBagElements(A);
  std::map<Node, Rational> elementsB = BagsUtils::getBagElements(B);

  std::map<Node, Rational> elements;

  for (const auto& [a, countA] : elementsA)
  {
    Node aProjection = TupleUtils::getTupleProjection(aIndices, a);
    aProjection = rewriter->rewrite(aProjection);
    Assert(aProjection.isConst());
    for (const auto& [b, countB] : elementsB)
    {
      Node bProjection = TupleUtils::getTupleProjection(bIndices, b);
      bProjection = rewriter->rewrite(bProjection);
      Assert(bProjection.isConst());
      if (aProjection == bProjection)
      {
        Node element = constructProductTuple(n, a, b);
        elements[element] = countA * countB;
      }
    }
  }

  Node ret = BagsUtils::constructConstantBagFromElements(n.getType(), elements);
  return ret;
}

Node BagsUtils::evaluateGroup(TNode n)
{
  Assert(n.getKind() == Kind::TABLE_GROUP);

  NodeManager* nm = n.getNodeManager();

  Node A = n[0];
  TypeNode bagType = A.getType();
  TypeNode partitionType = n.getType();

  std::vector<uint32_t> indices =
      n.getOperator().getConst<ProjectOp>().getIndices();

  std::map<Node, Rational> elements = BagsUtils::getBagElements(A);
  Trace("bags-group") << "elements: " << elements << std::endl;
  // a simple map from elements to equivalent classes with this invariant:
  // each key element must appear exactly once in one of the values.
  std::map<Node, std::set<Node>> sets;
  std::set<Node> emptyClass;
  for (const auto& pair : elements)
  {
    // initially each singleton element is an equivalence class
    sets[pair.first] = {pair.first};
  }
  for (std::map<Node, Rational>::iterator i = elements.begin();
       i != elements.end();
       ++i)
  {
    if (sets[i->first].empty())
    {
      // skip this element since its equivalent class has already been processed
      continue;
    }
    std::map<Node, Rational>::iterator j = i;
    ++j;
    while (j != elements.end())
    {
      if (TupleUtils::sameProjection(indices, i->first, j->first))
      {
        // add element j to the equivalent class
        sets[i->first].insert(j->first);
        // mark the equivalent class of j as processed
        sets[j->first] = emptyClass;
      }
      ++j;
    }
  }

  // construct the partition parts
  std::map<Node, Rational> parts;
  for (std::pair<Node, std::set<Node>> pair : sets)
  {
    const std::set<Node>& eqc = pair.second;
    if (eqc.empty())
    {
      continue;
    }
    std::vector<Node> bags;
    for (const Node& node : eqc)
    {
      Node bag =
          nm->mkNode(Kind::BAG_MAKE, node, nm->mkConstInt(elements[node]));
      bags.push_back(bag);
    }
    Node part = computeDisjointUnion(bagType, bags);
    // each part in the partitions has multiplicity one
    parts[part] = Rational(1);
  }
  // an empty table has no parts
  Node ret = constructConstantBagFromElements(partitionType, parts);
  Trace("bags-group") << "ret: " << ret << std::endl;
  return ret;
}

Node BagsUtils::evaluateTableProject(TNode n)
{
  Assert(n.getKind() == Kind::TABLE_PROJECT);
  Node bagMap = BagReduction::reduceProjectOperator(n);
  Node ret = evaluateBagMap(bagMap);
  return ret;
}

std::pair<std::vector<uint32_t>, std::vector<uint32_t>>
BagsUtils::splitTableJoinIndices(Node n)
{
  ProjectOp op = n.getOperator().getConst<ProjectOp>();
  const std::vector<uint32_t>& indices = op.getIndices();
  size_t joinSize = indices.size() / 2;
  std::vector<uint32_t> indices1(joinSize), indices2(joinSize);

  // Pairs are (m1 n1 ... mk nk). Type rules reject an odd length.
  Assert(indices.size() % 2 == 0);
  for (size_t i = 0, index = 0; i < indices.size(); i += 2, ++index)
  {
    indices1[index] = indices[i];
    indices2[index] = indices[i + 1];
  }
  return std::make_pair(indices1, indices2);
}

Node BagsUtils::mkCountDef(NodeManager* nm, const Node& count)
{
  if (count.getKind() != Kind::BAG_COUNT)
  {
    return Node::null();
  }
  Node e = count[0];
  Node t = count[1];
  Node zero = nm->mkConstInt(Rational(0));
  Node one = nm->mkConstInt(Rational(1));
  Kind k = t.getKind();
  switch (k)
  {
    // (bag.count e bag.empty) = 0
    case Kind::BAG_EMPTY: return zero;
    // (bag.count e (bag x c)) = (ite (and (= e x) (>= c 1)) c 0)
    case Kind::BAG_MAKE:
    {
      Node same = nm->mkNode(Kind::EQUAL, e, t[0]);
      Node geq = nm->mkNode(Kind::GEQ, t[1], one);
      return nm->mkNode(Kind::ITE, same.andNode(geq), t[1], zero);
    }
    // (bag.count e (bag.setof A)) = (ite (>= (bag.count e A) 1) 1 0)
    case Kind::BAG_SETOF:
    {
      Node countA = nm->mkNode(Kind::BAG_COUNT, e, t[0]);
      Node geq = nm->mkNode(Kind::GEQ, countA, one);
      return nm->mkNode(Kind::ITE, geq, one, zero);
    }
    case Kind::BAG_UNION_DISJOINT:
    case Kind::BAG_UNION_MAX:
    case Kind::BAG_INTER_MIN:
    case Kind::BAG_DIFFERENCE_SUBTRACT:
    case Kind::BAG_DIFFERENCE_REMOVE:
    {
      Node countA = nm->mkNode(Kind::BAG_COUNT, e, t[0]);
      Node countB = nm->mkNode(Kind::BAG_COUNT, e, t[1]);
      switch (k)
      {
        // (+ countA countB)
        case Kind::BAG_UNION_DISJOINT:
          return nm->mkNode(Kind::ADD, countA, countB);
        // (ite (> countA countB) countA countB)
        case Kind::BAG_UNION_MAX:
          return nm->mkNode(
              Kind::ITE, nm->mkNode(Kind::GT, countA, countB), countA, countB);
        // (ite (< countA countB) countA countB)
        case Kind::BAG_INTER_MIN:
          return nm->mkNode(
              Kind::ITE, nm->mkNode(Kind::LT, countA, countB), countA, countB);
        // (ite (>= countA countB) (- countA countB) 0)
        case Kind::BAG_DIFFERENCE_SUBTRACT:
          return nm->mkNode(Kind::ITE,
                            {nm->mkNode(Kind::GEQ, countA, countB),
                             nm->mkNode(Kind::SUB, countA, countB),
                             zero});
        // (ite (<= countB 0) countA 0)
        default:
          Assert(k == Kind::BAG_DIFFERENCE_REMOVE);
          return nm->mkNode(
              Kind::ITE, nm->mkNode(Kind::LEQ, countB, zero), countA, zero);
      }
    }
    default: break;
  }
  return Node::null();
}

Node BagsUtils::mkBagMakeSplit(NodeManager* nm, const Node& n)
{
  Assert(n.getKind() == Kind::BAG_MAKE);
  Node empty = nm->mkConst(EmptyBag(n.getType()));
  Node equal = nm->mkNode(Kind::EQUAL, n, empty);
  Node geq = nm->mkNode(Kind::GEQ, n[1], nm->mkConstInt(Rational(1)));
  Node isEmpty = geq.notNode().andNode(equal);
  Node isNotEmpty = geq.andNode(equal.notNode());
  return isEmpty.orNode(isNotEmpty);
}

bool BagsUtils::isSubstitutionBlocked(NodeManager* nm,
                                      const Node& f,
                                      const std::vector<Node>& args)
{
  // A constant function, e.g. (lambda ((y Int)) false), is not a LAMBDA node
  // but is printed as one, so it is converted the same way here.
  Node lambda = uf::FunctionConst::toLambda(f);
  if (lambda.isNull())
  {
    return false;
  }
  if (lambda[0].getNumChildren() != args.size())
  {
    return true;
  }
  if (!expr::hasClosure(lambda[1]))
  {
    // A body without binders binds no variable, so only a repeated variable of
    // f blocks substitution. This avoids the conversions below in the common
    // case.
    std::unordered_set<Node> vars(lambda[0].begin(), lambda[0].end());
    return vars.size() != args.size();
  }
  if (ElimShadowNodeConverter::eliminateShadow(lambda) != lambda)
  {
    return true;
  }
  // a free variable of an argument must not be bound in the body of f
  std::unordered_set<Node> fvs;
  for (const Node& a : args)
  {
    expr::getFreeVariables(a, fvs);
  }
  if (fvs.empty())
  {
    return false;
  }
  ElimShadowNodeConverter esnc(nm, lambda, fvs);
  return esnc.convert(lambda[1]) != lambda[1];
}

Node BagsUtils::mkApplyArgs(NodeManager* nm,
                            const Node& f,
                            const std::vector<Node>& args,
                            bool& blocked)
{
  blocked = isSubstitutionBlocked(nm, f, args);
  Node lambda = uf::FunctionConst::toLambda(f);
  if (!lambda.isNull() && !blocked)
  {
    std::vector<Node> vars(lambda[0].begin(), lambda[0].end());
    return lambda[1].substitute(
        vars.begin(), vars.end(), args.begin(), args.end());
  }
  std::vector<Node> children{f};
  children.insert(children.end(), args.begin(), args.end());
  return nm->mkNode(Kind::APPLY_UF, children);
}

Node BagsUtils::mkApply(NodeManager* nm, const Node& f, const Node& x)
{
  bool blocked;
  return mkApplyArgs(nm, f, {x}, blocked);
}

Node BagsUtils::mkApply2(NodeManager* nm,
                         const Node& f,
                         const Node& x,
                         const Node& y)
{
  bool blocked;
  return mkApplyArgs(nm, f, {x, y}, blocked);
}

Node BagsUtils::mkFoldBagMake(NodeManager* nm, const Node& n, bool& blocked)
{
  Assert(n.getKind() == Kind::BAG_FOLD && n[2].getKind() == Kind::BAG_MAKE
         && n[2][1].isConst() && n[2][1].getConst<Rational>().sgn() > 0);
  Node f = n[0];
  Node ret = n[1];
  Node x = n[2][0];
  Rational count = n[2][1].getConst<Rational>();
  blocked = false;
  while (!count.isZero())
  {
    // Each application is checked, since an earlier one may add a free
    // variable of f to ret. For example, the second application of
    //   f = (lambda ((a Int) (b Bool)) (and b (> z a) (exists ((z Int)) ...)))
    // for z bound by a quantifier above, would capture z.
    bool stepBlocked;
    ret = mkApplyArgs(nm, f, {x, ret}, stepBlocked);
    blocked = blocked || stepBlocked;
    count = count - 1;
  }
  return ret;
}

Node BagsUtils::mkFilterUp(NodeManager* nm, const Node& count)
{
  if (count.getKind() != Kind::BAG_COUNT
      || count[1].getKind() != Kind::BAG_FILTER)
  {
    return Node::null();
  }
  Node e = count[0];
  Node p = count[1][0];
  Node countA = nm->mkNode(Kind::BAG_COUNT, e, count[1][1]);
  Node pOfe = mkApply(nm, p, e);
  Node included = pOfe.andNode(count.eqNode(countA));
  Node excluded =
      pOfe.notNode().andNode(count.eqNode(nm->mkConstInt(Rational(0))));
  return included.orNode(excluded);
}

Node BagsUtils::mkFilterDown(NodeManager* nm, const Node& count)
{
  if (count.getKind() != Kind::BAG_COUNT
      || count[1].getKind() != Kind::BAG_FILTER)
  {
    return Node::null();
  }
  Node e = count[0];
  Node p = count[1][0];
  Node countA = nm->mkNode(Kind::BAG_COUNT, e, count[1][1]);
  Node pOfe = mkApply(nm, p, e);
  return pOfe.andNode(count.eqNode(countA));
}

Node BagsUtils::mkInjectivity(NodeManager* nm, const Node& f)
{
  TypeNode domainType = f.getType().getArgTypes()[0];
  BoundVarManager* bvm = nm->getBoundVarManager();
  Node x =
      bvm->mkBoundVar(BoundVarId::BAGS_INJECTIVE_FIRST, f, "x", domainType);
  Node y =
      bvm->mkBoundVar(BoundVarId::BAGS_INJECTIVE_SECOND, f, "y", domainType);
  Node fx = mkApply(nm, f, x);
  Node fy = mkApply(nm, f, y);
  Node sameImage = fx.eqNode(fy);
  Node same = x.eqNode(y);
  Node body = sameImage.impNode(same);
  Node vars = nm->mkNode(Kind::BOUND_VAR_LIST, x, y);
  return nm->mkNode(Kind::FORALL, vars, body);
}

Node BagsUtils::mkMapUpInjective(NodeManager* nm, const Node& n, const Node& x)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  Node countA = nm->mkNode(Kind::BAG_COUNT, x, n[1]);
  Node countN = nm->mkNode(Kind::BAG_COUNT, mkApply(nm, n[0], x), n);
  return countA.eqNode(countN);
}

Node BagsUtils::mkMapDownInjective(NodeManager* nm,
                                   const Node& n,
                                   const Node& y)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  Node k = nm->getSkolemManager()->mkSkolemFunction(
      SkolemId::BAGS_MAP_PREIMAGE_INJECTIVE, {n[0], n[1], y});
  Node countY = nm->mkNode(Kind::BAG_COUNT, y, n);
  Node countK = nm->mkNode(Kind::BAG_COUNT, k, n[1]);
  Node fk = mkApply(nm, n[0], k);
  Node isPreimage = y.eqNode(fk);
  Node zero = nm->mkConstInt(Rational(0));
  Node ite = nm->mkNode(Kind::ITE, isPreimage, countK, zero);
  return countY.eqNode(ite);
}

Node BagsUtils::mkMapUp(NodeManager* nm, const Node& n, const Node& x)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  Node countA = nm->mkNode(Kind::BAG_COUNT, x, n[1]);
  Node fx = mkApply(nm, n[0], x);
  Node countN = nm->mkNode(Kind::BAG_COUNT, fx, n);
  return nm->mkNode(Kind::LEQ, countA, countN);
}

Node BagsUtils::mkMapDown(NodeManager* nm,
                          const Node& n,
                          const Node& e,
                          const Node& count)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  Node f = n[0];
  Node A = n[1];
  SkolemManager* sm = nm->getSkolemManager();
  Node one = nm->mkConstInt(Rational(1));
  Node zero = nm->mkConstInt(Rational(0));
  // u enumerates the distinct elements of A, and size is their number
  Node uf = sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS, {A});
  Node size = sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS_SIZE, {A});
  // (sum i) is the sum of the multiplicities of those among (u 1) ... (u i)
  // that f maps to e
  Node sum = sm->mkSkolemFunction(SkolemId::BAGS_MAP_SUM, {f, A, e});

  // (= (sum 0) 0)
  Node sumZero = nm->mkNode(Kind::APPLY_UF, sum, zero);
  Node baseCase = sumZero.eqNode(zero);
  // (= (sum size) count)
  Node totalSum = nm->mkNode(Kind::APPLY_UF, sum, size);
  Node totalSumIsCount = totalSum.eqNode(count);

  BoundVarManager* bvm = nm->getBoundVarManager();
  Node i =
      bvm->mkBoundVar(BoundVarId::BAGS_FIRST_INDEX, n, "i", nm->integerType());
  Node j =
      bvm->mkBoundVar(BoundVarId::BAGS_SECOND_INDEX, n, "j", nm->integerType());
  Node iList = nm->mkNode(Kind::BOUND_VAR_LIST, i);
  Node jList = nm->mkNode(Kind::BOUND_VAR_LIST, j);
  Node iMinusOne = nm->mkNode(Kind::SUB, i, one);
  Node ufI = nm->mkNode(Kind::APPLY_UF, uf, i);
  Node ufJ = nm->mkNode(Kind::APPLY_UF, uf, j);
  Node fUfI = mkApply(nm, f, ufI);
  Node iGeqOne = nm->mkNode(Kind::GEQ, i, one);
  Node iLeqSize = nm->mkNode(Kind::LEQ, i, size);
  Node intervalI = nm->mkNode(Kind::AND, iGeqOne, iLeqSize);
  Node sumI = nm->mkNode(Kind::APPLY_UF, sum, i);
  Node sumIMinusOne = nm->mkNode(Kind::APPLY_UF, sum, iMinusOne);
  Node countUfI = nm->mkNode(Kind::BAG_COUNT, ufI, A);
  Node added = nm->mkNode(Kind::ADD, sumIMinusOne, countUfI);
  Node addMultiplicity = sumI.eqNode(added);
  Node previousValue = sumI.eqNode(sumIMinusOne);
  Node fUfIIsE = fUfI.eqNode(e);
  Node distinct = nm->mkNode(Kind::DISTINCT, fUfI, e);
  Node geqOne = nm->mkNode(Kind::GEQ, countUfI, one);

  // (forall ((j Int)) (or (not (and (< i j) (<= j size))) (not (= (u i) (u
  // j)))))
  Node iLtJ = nm->mkNode(Kind::LT, i, j);
  Node jLeqSize = nm->mkNode(Kind::LEQ, j, size);
  Node intervalJ = nm->mkNode(Kind::AND, iLtJ, jLeqSize);
  Node ufIIsUfJ = ufI.eqNode(ufJ);
  Node notEqual = ufIIsUfJ.negate();
  Node bodyJ = nm->mkNode(Kind::OR, intervalJ.negate(), notEqual);
  Node forAllJ =
      quantifiers::BoundedIntegers::mkBoundedForall(nm, jList, bodyJ);
  Node disjunct1 = nm->mkNode(Kind::AND, fUfIIsE, addMultiplicity);
  Node disjunct2 = nm->mkNode(Kind::AND, distinct, previousValue);
  Node orNode = disjunct1.orNode(disjunct2);
  Node andNode = nm->mkNode(Kind::AND, {forAllJ, geqOne, orNode});
  Node bodyI = nm->mkNode(Kind::OR, intervalI.negate(), andNode);
  Node forAllI =
      quantifiers::BoundedIntegers::mkBoundedForall(nm, iList, bodyI);
  Node sizeGeqZero = nm->mkNode(Kind::GEQ, size, zero);
  return nm->mkNode(Kind::AND,
                    {baseCase, totalSumIsCount, forAllI, sizeGeqZero});
}

Node BagsUtils::mkMapUp2(NodeManager* nm,
                         const Node& n,
                         const Node& y,
                         const Node& x)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  Node f = n[0];
  Node A = n[1];
  SkolemManager* sm = nm->getSkolemManager();
  Node one = nm->mkConstInt(Rational(1));
  Node uf = sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS, {A});
  Node size = sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS_SIZE, {A});
  Node xInA = mkMember(nm, x, A);
  Node fx = mkApply(nm, f, x);
  Node fxIsY = fx.eqNode(y);
  Node notEqual = fxIsY.negate();
  // k is the index of x among the distinct elements of A
  Node k = sm->mkSkolemFunction(SkolemId::BAGS_MAP_INDEX, {n, uf, size, y, x});
  Node kGeqOne = nm->mkNode(Kind::GEQ, k, one);
  Node kLeqSize = nm->mkNode(Kind::LEQ, k, size);
  Node inRange = nm->mkNode(Kind::AND, kGeqOne, kLeqSize);
  Node ufK = nm->mkNode(Kind::APPLY_UF, uf, k);
  Node ufKIsX = ufK.eqNode(x);
  Node andNode = nm->mkNode(Kind::AND, inRange, ufKIsX);
  Node orNode = nm->mkNode(Kind::OR, notEqual, andNode);
  return nm->mkNode(Kind::IMPLIES, xInA, orNode);
}

Node BagsUtils::mkProductUp(NodeManager* nm,
                            const Node& n,
                            const Node& x,
                            const Node& y)
{
  Assert(n.getKind() == Kind::TABLE_PRODUCT);
  Node t = constructProductTuple(n, x, y);
  Node count = nm->mkNode(Kind::BAG_COUNT, t, n);
  Node countX = nm->mkNode(Kind::BAG_COUNT, x, n[0]);
  Node countY = nm->mkNode(Kind::BAG_COUNT, y, n[1]);
  Node product = nm->mkNode(Kind::MULT, countX, countY);
  return count.eqNode(product);
}

Node BagsUtils::mkGroupPart(NodeManager* nm, const Node& g, const Node& x)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  Node part = nm->getSkolemManager()->mkSkolemFunction(
      SkolemId::TABLES_GROUP_PART, {g});
  return nm->mkNode(Kind::APPLY_UF, part, x);
}

Node BagsUtils::mkMember(NodeManager* nm, const Node& e, const Node& A)
{
  Node count = nm->mkNode(Kind::BAG_COUNT, e, A);
  return nm->mkNode(Kind::GEQ, count, nm->mkConstInt(Rational(1)));
}

Node BagsUtils::mkGroupEmpty(NodeManager* nm, const Node& g)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  Node empty = nm->mkConst(EmptyBag(g.getType()));
  return g.eqNode(empty);
}

Node BagsUtils::mkGroupUp1(NodeManager* nm, const Node& g, const Node& x)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  Node A = g[0];
  Node px = mkGroupPart(nm, g, x);
  Node countXPart = nm->mkNode(Kind::BAG_COUNT, x, px);
  Node countXA = nm->mkNode(Kind::BAG_COUNT, x, A);
  Node sameMultiplicity = countXPart.eqNode(countXA);
  Node countPart = nm->mkNode(Kind::BAG_COUNT, px, g);
  Node partMember = countPart.eqNode(nm->mkConstInt(Rational(1)));
  Node empty = nm->mkConst(EmptyBag(A.getType()));
  Node countEmpty = nm->mkNode(Kind::BAG_COUNT, empty, g);
  Node emptyNotMember = countEmpty.eqNode(nm->mkConstInt(Rational(0)));
  return nm->mkNode(Kind::AND, {sameMultiplicity, partMember, emptyNotMember});
}

Node BagsUtils::mkGroupUp2(NodeManager* nm, const Node& g, const Node& x)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  Node px = mkGroupPart(nm, g, x);
  Node empty = nm->mkConst(EmptyBag(g[0].getType()));
  return px.eqNode(empty);
}

Node BagsUtils::mkGroupDown(NodeManager* nm,
                            const Node& g,
                            const Node& B,
                            const Node& x)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  Node countXB = nm->mkNode(Kind::BAG_COUNT, x, B);
  Node countXA = nm->mkNode(Kind::BAG_COUNT, x, g[0]);
  Node sameMultiplicity = countXB.eqNode(countXA);
  Node px = mkGroupPart(nm, g, x);
  Node partIsB = px.eqNode(B);
  return nm->mkNode(Kind::AND, sameMultiplicity, partIsB);
}

Node BagsUtils::mkGroupPartCount(NodeManager* nm, const Node& g, const Node& B)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  Node k = nm->getSkolemManager()->mkSkolemFunction(
      SkolemId::TABLES_GROUP_PART_ELEMENT, {g, B});
  Node countB = nm->mkNode(Kind::BAG_COUNT, B, g);
  Node countBIsOne = countB.eqNode(nm->mkConstInt(Rational(1)));
  Node pk = mkGroupPart(nm, g, k);
  Node bIsPart = B.eqNode(pk);
  Node kInB = mkMember(nm, k, B);
  Node countKA = nm->mkNode(Kind::BAG_COUNT, k, g[0]);
  Node countKB = nm->mkNode(Kind::BAG_COUNT, k, B);
  Node sameMultiplicity = countKA.eqNode(countKB);
  return nm->mkNode(Kind::AND, {countBIsOne, bIsPart, kInB, sameMultiplicity});
}

Node BagsUtils::mkGroupProjection(const Node& g, const Node& x)
{
  Assert(g.getKind() == Kind::TABLE_GROUP);
  const std::vector<uint32_t>& indices =
      g.getOperator().getConst<ProjectOp>().getIndices();
  return TupleUtils::getTupleProjection(indices, x);
}

Node BagsUtils::mkGroupSameProjection(
    NodeManager* nm, const Node& g, const Node& B, const Node& x, const Node& y)
{
  Node projX = mkGroupProjection(g, x);
  Node projY = mkGroupProjection(g, y);
  Node sameProjection = projX.eqNode(projY);
  Node px = mkGroupPart(nm, g, x);
  Node py = mkGroupPart(nm, g, y);
  Node samePart = px.eqNode(py);
  Node partIsB = px.eqNode(B);
  return nm->mkNode(Kind::AND, sameProjection, samePart, partIsB);
}

Node BagsUtils::mkGroupSamePart(
    NodeManager* nm, const Node& g, const Node& B, const Node& x, const Node& y)
{
  Node countYB = nm->mkNode(Kind::BAG_COUNT, y, B);
  Node countYA = nm->mkNode(Kind::BAG_COUNT, y, g[0]);
  Node sameMultiplicity = countYB.eqNode(countYA);
  Node px = mkGroupPart(nm, g, x);
  Node py = mkGroupPart(nm, g, y);
  Node samePart = px.eqNode(py);
  Node partIsB = px.eqNode(B);
  return nm->mkNode(Kind::AND, sameMultiplicity, samePart, partIsB);
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal
