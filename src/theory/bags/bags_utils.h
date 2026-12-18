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

#include <expr/node.h>

#include "cvc5_private.h"

#ifndef CVC5__THEORY__BAGS__UTILS_H
#define CVC5__THEORY__BAGS__UTILS_H

#include "theory/theory_rewriter.h"

namespace cvc5::internal {
namespace theory {
namespace bags {

class BagsUtils
{
 public:
  /**
   * @param bagType type of bags
   * @param bags a vector of bag nodes
   * @return disjoint union of these bags
   */
  static Node computeDisjointUnion(TypeNode bagType,
                                   const std::vector<Node>& bags);
  /**
   * Returns true if n is considered a to be a (canonical) constant bag value.
   * A canonical bag value is one whose AST is:
   *   (bag.union_disjoint (bag e1 c1) ...
   *      (bag.union_disjoint (bag e_{n-1} c_{n-1}) (bag e_n c_n))))
   * where c1 ... cn are positive integers, e1 ... en are constants, and the
   * node identifier of these constants are such that: e1 < ... < en.
   * Also handles the corner cases of empty bag and bag constructed by bag
   */
  static bool isConstant(TNode n);
  /**
   * check whether all children of the given node are constants
   */
  static bool areChildrenConstants(TNode n);
  /**
   * evaluate the node n to a constant value.
   * As a precondition, children of n should be constants.
   */
  static Node evaluate(Rewriter* rewriter, TNode n);

  /**
   * get the elements along with their multiplicities in a given bag
   * @param n a constant node whose type is a bag
   * @return a map whose keys are constant elements and values are
   * multiplicities
   */
  static std::map<Node, Rational> getBagElements(TNode n);

  /**
   * construct a constant bag from constant elements
   * @param t the type of the returned bag
   * @param elements a map whose keys are constant elements and values are
   *        multiplicities
   * @return a constant bag that contains
   */
  static Node constructConstantBagFromElements(
      TypeNode t, const std::map<Node, Rational>& elements);

  /**
   * construct a constant bag from node elements
   * @param t the type of the returned bag
   * @param elements a map whose keys are constant elements and values are
   *        multiplicities
   * @return a constant bag that contains
   */
  static Node constructBagFromElements(TypeNode t,
                                       const std::map<Node, Node>& elements);

  /**
   * @param n has the form (bag.fold f t A) where A is a constant bag
   * @return a single value which is the result of the fold
   */
  static Node evaluateBagFold(TNode n);

  /**
   * @param n has the form (bag.partition r A) where A is a constant bag
   * @return a partition of A based on the equivalence relation r
   */
  static Node evaluateBagPartition(Rewriter* rewriter, TNode n);

  /**
   * @param n has the form ((_ table.aggr n1 ... n_k) f initial A)
   * where initial and A are constants
   * @return the aggregation result.
   */
  static Node evaluateTableAggregate(TNode n);

  /**
   * @param n has the form (bag.filter p A) where A is a constant bag
   * @return A filtered with predicate p
   */
  static Node evaluateBagFilter(TNode n);

  /**
   * @param n of the form (table.product A B) where A , B of types (Bag T1),
   * (Bag T2) respectively.
   * @param e1 a tuple of type T1 of the form (tuple a1 ... an)
   * @param e2 a tuple of type T2 of the form (tuple b1 ... bn)
   * @return  (tuple a1 ... an b1 ... bn)
   */
  static Node constructProductTuple(TNode n, TNode e1, TNode e2);

  /**
   * @param n of the form (table.product A B) where A, B are constants
   * @return the evaluation of the cross product of A B
   */
  static Node evaluateProduct(TNode n);

  /**
   * @param n of the form ((_ table.join (m_1 n_1 ... m_k n_k) ) A B) where
   * A, B are constants
   * @return the evaluation of inner joining tables A B on columns (m_1, n_1,
   * ..., m_k, n_k)
   */
  static Node evaluateJoin(Rewriter* rewriter, TNode n);

  /**
   * @param n of the form ((_ table.group (n_1 ... n_k) ) A) where A is a
   * constant table
   * @return a partition of A such that each part contains tuples with the same
   * projection with indices n_1 ... n_k
   */
  static Node evaluateGroup(TNode n);

  /**
   * @param n of the form ((_ table.project i_1 ... i_n) A) where A is a
   * constant
   * @return the evaluation of the projection
   */
  static Node evaluateTableProject(TNode n);

  /**
   * @param n has the form ((_ table.join m1 n1 ... mk nk) A B)) where A, B are
   * tables and m1 n1 ... mk nk are indices
   * @return the pair <[m1 ... mk], [n1 ... nk]>
   */
  static std::pair<std::vector<uint32_t>, std::vector<uint32_t>>
  splitTableJoinIndices(Node n);

  /**
   * The multiplicity of an element in a bag operator, in terms of the
   * multiplicities of that element in the arguments of the operator. This is
   * the right-hand side of the conclusion of ProofRule::BAGS_COUNT_DEF. For
   * example, for (bag.count e (bag.union_disjoint A B)) it returns
   * (+ (bag.count e A) (bag.count e B)).
   *
   * @param nm The node manager
   * @param count A term of the form (bag.count e t)
   * @return the multiplicity of e in t, or null if the kind of t is not one of
   * bag.empty, bag, bag.union_disjoint, bag.union_max, bag.inter_min,
   * bag.difference_subtract, bag.difference_remove, bag.setof.
   */
  static Node mkCountDef(NodeManager* nm, const Node& count);

  /**
   * The conclusion of ProofRule::BAGS_MAKE_SPLIT, which is the lemma
   *   (or (and (not (>= c 1)) (= (bag x c) (as bag.empty (Bag E))))
   *       (and (>= c 1) (not (= (bag x c) (as bag.empty (Bag E))))))
   *
   * @param nm The node manager
   * @param n A term of the form (bag x c)
   * @return the lemma above
   */
  static Node mkBagMakeSplit(NodeManager* nm, const Node& n);

  /**
   * Whether f is a lambda that mkApply and mkApply2 do not substitute args
   * into. They substitute only if f has one variable per argument, f binds
   * none of its variables again, unlike
   *   (lambda ((x Int)) (exists ((x Int)) (> x 0)))
   * and the body of f binds no free variable of args, unlike
   *   f = (lambda ((x Int)) (exists ((y Int)) (> x y))), args = (y)
   * for y bound by a quantifier above. Otherwise, they return the application
   * (APPLY_UF), which the proof signature does not: its $bags_apply
   * substitutes in the first example, and fails in the second. Hence the
   * proof rules that apply f to args do not apply then.
   *
   * @param nm The node manager
   * @param f A function
   * @param args The arguments of f
   * @return true if f is a lambda that is not applied to args by substitution
   */
  static bool isSubstitutionBlocked(NodeManager* nm,
                                    const Node& f,
                                    const std::vector<Node>& args);

  /**
   * The application of the function f to x, written (f x) below. A lambda is
   * applied by substituting x for its variable, so that the rules below are
   * first-order when f is a lambda:
   *   f = (lambda ((y Int)) (> y 0)), x = 5   returns   (> 5 0)
   *   f = p, a declared function               returns   (p 5)
   * The application (APPLY_UF) is returned instead if substitution is
   * blocked, see isSubstitutionBlocked.
   *
   * @param nm The node manager
   * @param f A function of one argument
   * @param x An argument of f
   * @return the application above
   */
  static Node mkApply(NodeManager* nm, const Node& f, const Node& x);

  /**
   * The application of the function f of two arguments to x and y, which
   * substitutes x and y for its variables if f is a lambda, under the same
   * conditions as mkApply:
   *   f = (lambda ((a Int) (b Int)) (+ a b)), x = 1, y = 2   returns (+ 1 2)
   */
  static Node mkApply2(NodeManager* nm,
                       const Node& f,
                       const Node& x,
                       const Node& y);

  /**
   * The value of (bag.fold f t (bag x c)) for a constant c > 0, which applies
   * f to x c times, by mkApply2:
   *   (bag.fold f t (bag x 2))   returns   (f x (f x t))
   * The value is c levels deep, e.g. a million for (bag x 1000000).
   *
   * @param nm The node manager
   * @param n A term of the form (bag.fold f t (bag x c)), with c > 0 constant
   * @param blocked Set to true if substitution is blocked for one of the
   * applications of f, see isSubstitutionBlocked
   * @return the value above
   */
  static Node mkFoldBagMake(NodeManager* nm, const Node& n, bool& blocked);

  /**
   * The conclusion of ProofRule::BAGS_FILTER_UP, which is
   *   (or (and (P e) (= count (bag.count e A)))
   *       (and (not (P e)) (= count 0)))
   * where (P e) is given by mkApply.
   *
   * @param nm The node manager
   * @param count A term of the form (bag.count e (bag.filter P A))
   * @return the formula above, or null if count does not have this form
   */
  static Node mkFilterUp(NodeManager* nm, const Node& count);

  /**
   * The conclusion of ProofRule::BAGS_FILTER_DOWN, which is
   *   (and (P e) (= count (bag.count e A)))
   * where (P e) is given by mkApply.
   *
   * @param nm The node manager
   * @param count A term of the form (bag.count e (bag.filter P A))
   * @return the formula above, or null if count does not have this form
   */
  static Node mkFilterDown(NodeManager* nm, const Node& count);

  /**
   * The conclusion of ProofRule::BAGS_MAP_UP, which is
   *   (<= (bag.count x A) (bag.count (f x) (bag.map f A)))
   * where (f x) is given by mkApply.
   *
   * @param nm The node manager
   * @param n A term of the form (bag.map f A)
   * @param x An element of the element type of A
   * @return the formula above
   */
  static Node mkMapUp(NodeManager* nm, const Node& n, const Node& x);

  /**
   * The injectivity formula of the function f of type (-> T U),
   *   (forall ((x T) (y T)) (=> (= (f x) (f y)) (= x y)))
   * where (f x) is given by mkApply, so that the formula is first-order when f
   * is a lambda. It is the premise of ProofRule::BAGS_MAP_UP_INJECTIVE and
   * ProofRule::BAGS_MAP_DOWN_INJECTIVE.
   */
  static Node mkInjectivity(NodeManager* nm, const Node& f);

  /**
   * The conclusion of ProofRule::BAGS_MAP_UP_INJECTIVE, which is
   *   (= (bag.count x A) (bag.count (f x) (bag.map f A)))
   * where (f x) is given by mkApply.
   *
   * @param nm The node manager
   * @param n A term of the form (bag.map f A)
   * @param x An element of the element type of A
   * @return the formula above
   */
  static Node mkMapUpInjective(NodeManager* nm, const Node& n, const Node& x);

  /**
   * The conclusion of ProofRule::BAGS_MAP_DOWN_INJECTIVE, which is
   *   (= (bag.count y (bag.map f A)) (ite (= y (f k)) (bag.count k A) 0))
   * where k is the skolem BAGS_MAP_PREIMAGE_INJECTIVE for f, A and y, and
   * (f k) is given by mkApply.
   *
   * @param nm The node manager
   * @param n A term of the form (bag.map f A)
   * @param y An element of the range of f
   * @return the formula above
   */
  static Node mkMapDownInjective(NodeManager* nm, const Node& n, const Node& y);

  /**
   * The conclusion of ProofRule::BAGS_MAP_DOWN, with count for
   * (bag.count e (bag.map f A)), see its documentation. The inference
   * generator gives the purification skolem of (bag.map f A) in count instead.
   *
   * @param nm The node manager
   * @param n A term of the form (bag.map f A)
   * @param e An element of the range of f
   * @param count The multiplicity of e in n
   * @return the formula of ProofRule::BAGS_MAP_DOWN
   */
  static Node mkMapDown(NodeManager* nm,
                        const Node& n,
                        const Node& e,
                        const Node& count);

  /**
   * The conclusion of ProofRule::BAGS_MAP_UP2, which is
   *   (=> (>= (bag.count x A) 1)
   *       (or (not (= (f x) y)) (and (and (>= k 1) (<= k n)) (= (u k) x))))
   * where u and n are the skolems BAGS_DISTINCT_ELEMENTS and
   * BAGS_DISTINCT_ELEMENTS_SIZE for A, and k is the skolem BAGS_MAP_INDEX.
   *
   * @param nm The node manager
   * @param n A term of the form (bag.map f A)
   * @param y An element of the range of f
   * @param x An element of the element type of A
   * @return the formula above
   */
  static Node mkMapUp2(NodeManager* nm,
                       const Node& n,
                       const Node& y,
                       const Node& x);

  /**
   * The conclusion of ProofRule::TABLES_PRODUCT_UP, which is
   *   (= (bag.count t n) (* (bag.count x A) (bag.count y B)))
   * where t is constructProductTuple(n, x, y).
   *
   * @param nm The node manager
   * @param n A term of the form (table.product A B)
   * @param x An element of A
   * @param y An element of B
   * @return the formula above
   */
  static Node mkProductUp(NodeManager* nm,
                          const Node& n,
                          const Node& x,
                          const Node& y);

  /**
   * The formulas of the proof rules for table.group below. In all of them, g is
   * ((_ table.group n1 ... nk) A), and (part x) is the part of x, i.e. the
   * application of the skolem TABLES_GROUP_PART for g to x. For example, for
   * g = ((_ table.group 0) A) and x = (tuple 1 2), (part x) is the bag of the
   * elements of A whose first component is 1.
   */
  /** (part x), see above */
  static Node mkGroupPart(NodeManager* nm, const Node& g, const Node& x);
  /** (>= (bag.count e A) 1) */
  static Node mkMember(NodeManager* nm, const Node& e, const Node& A);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_EMPTY, which is
   *   (= g (as bag.empty (Bag (Table T))))
   */
  static Node mkGroupEmpty(NodeManager* nm, const Node& g);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_UP1, which is
   *   (and (= (bag.count x (part x)) (bag.count x A))
   *        (= (bag.count (part x) g) 1)
   *        (= (bag.count (as bag.empty (Table T)) g) 0))
   */
  static Node mkGroupUp1(NodeManager* nm, const Node& g, const Node& x);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_UP2, which is
   *   (= (part x) (as bag.empty (Table T)))
   */
  static Node mkGroupUp2(NodeManager* nm, const Node& g, const Node& x);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_DOWN, which is
   *   (and (= (bag.count x B) (bag.count x A)) (= (part x) B))
   */
  static Node mkGroupDown(NodeManager* nm,
                          const Node& g,
                          const Node& B,
                          const Node& x);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_PART_COUNT, which is
   *   (and (= (bag.count B g) 1) (= B (part k)) (>= (bag.count k B) 1)
   *        (= (bag.count k A) (bag.count k B)))
   * where k is the skolem TABLES_GROUP_PART_ELEMENT for g and B.
   */
  static Node mkGroupPartCount(NodeManager* nm, const Node& g, const Node& B);
  /**
   * The projection of the tuple x on the indices n1 ... nk of g, as a tuple of
   * selectors, e.g. (tuple ((_ tuple.select 0) x)) for g above.
   */
  static Node mkGroupProjection(const Node& g, const Node& x);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_SAME_PROJECTION, which is
   *   (and (= px py) (= (part x) (part y)) (= (part x) B))
   * where px and py are the projections of x and y, see mkGroupProjection.
   */
  static Node mkGroupSameProjection(NodeManager* nm,
                                    const Node& g,
                                    const Node& B,
                                    const Node& x,
                                    const Node& y);
  /**
   * The conclusion of ProofRule::TABLES_GROUP_SAME_PART, which is
   *   (and (= (bag.count y B) (bag.count y A)) (= (part x) (part y))
   *        (= (part x) B))
   */
  static Node mkGroupSamePart(NodeManager* nm,
                              const Node& g,
                              const Node& B,
                              const Node& x,
                              const Node& y);

 private:
  /**
   * The application of f to args of mkApply and mkApply2.
   *
   * @param nm The node manager
   * @param f A function
   * @param args The arguments of f
   * @param blocked Set to whether substitution is blocked, see
   * isSubstitutionBlocked
   * @return the application of f to args, see mkApply
   */
  static Node mkApplyArgs(NodeManager* nm,
                          const Node& f,
                          const std::vector<Node>& args,
                          bool& blocked);

  /**
   * a high order helper function that return a constant bag that is the result
   * of (op A B) where op is a binary operator and A, B are constant bags.
   * The result is computed from the elements of A (elementsA with iterator itA)
   * and elements of B (elementsB with iterator itB).
   * The arguments below specify how these iterators are used to generate the
   * elements of the result (elements).
   * @param n a node whose kind is a binary operator (bag.union_disjoint,
   * union_max, intersection_min, difference_subtract, difference_remove) and
   * whose children are constant bags.
   * @param equal a lambda expression that receives (elements, itA, itB) and
   * specify the action that needs to be taken when the elements of itA, itB are
   * equal.
   * @param less a lambda expression that receives (elements, itA, itB) and
   * specify the action that needs to be taken when the element itA is less than
   * the element of itB.
   * @param greaterOrEqual less a lambda expression that receives (elements,
   * itA, itB) and specify the action that needs to be taken when the element
   * itA is greater than or equal than the element of itB.
   * @param remainderOfA a lambda expression that receives (elements, elementsA,
   * itA) and specify the action that needs to be taken to the remaining
   * elements of A when all elements of B are visited.
   * @param remainderOfB a lambda expression that receives (elements, elementsB,
   * itB) and specify the action that needs to be taken to the remaining
   * elements of B when all elements of A are visited.
   * @return a constant bag that the result of (op n[0] n[1])
   */
  template <typename T1, typename T2, typename T3, typename T4, typename T5>
  static Node evaluateBinaryOperation(const TNode& n,
                                      T1&& equal,
                                      T2&& less,
                                      T3&& greaterOrEqual,
                                      T4&& remainderOfA,
                                      T5&& remainderOfB);
  /**
   * evaluate n as follows:
   * - (bag a 0) = (as bag.empty T) where T is the type of the original bag
   * - (bag a (-c)) = (as bag.empty T) where T is the type the original bag,
   *                                and c > 0 is a constant
   */
  static Node evaluateMakeBag(TNode n);

  /**
   * returns the multiplicity in a constant bag
   * @param n has the form (bag.count x A) where x, A are constants
   * @return the multiplicity of element x in bag A.
   */
  static Node evaluateBagCount(TNode n);

  /**
   * @param n has the form (bag.setof A) where A is a constant bag
   * @return a constant bag constructed from the elements in A where each
   * element has multiplicity one
   */
  static Node evaluateSetof(TNode n);

  /**
   * evaluates union disjoint node such that the returned node is a canonical
   * bag that has the form
   * (bag.union_disjoint (bag e1 c1) ...
   *   (bag.union_disjoint  * (bag e_{n-1} c_{n-1}) (bag e_n c_n)))) where
   *   c1... cn are positive integers, e1 ... en are constants, and the node
   * identifier of these constants are such that: e1 < ... < en.
   * @param n has the form (bag.union_disjoint A B) where A, B are constant bags
   * @return the union disjoint of A and B
   */
  static Node evaluateUnionDisjoint(TNode n);
  /**
   * @param n has the form (bag.union_max A B) where A, B are constant bags
   * @return the union max of A and B
   */
  static Node evaluateUnionMax(TNode n);
  /**
   * @param n has the form (bag.inter_min A B) where A, B are constant bags
   * @return the intersection min of A and B
   */
  static Node evaluateIntersectionMin(TNode n);
  /**
   * @param n has the form (bag.difference_subtract A B) where A, B are constant
   * bags
   * @return the difference subtract of A and B
   */
  static Node evaluateDifferenceSubtract(TNode n);
  /**
   * @param n has the form (bag.difference_remove A B) where A, B are constant
   * bags
   * @return the difference remove of A and B
   */
  static Node evaluateDifferenceRemove(TNode n);
  /**
   * @param n has the form (bag.choose A) where A is a constant bag
   * @return x if n has the form (bag.choose (bag x c)). Otherwise an error is
   * thrown.
   */
  static Node evaluateChoose(TNode n);
  /**
   * @param n has the form (bag.card A) where A is a constant bag
   * @return the number of elements in bag A
   */
  static Node evaluateCard(TNode n);
  /**
   * @param n has the form (bag.map f A) where A is a constant bag
   * @return a constant bag constructed from the images of elements in A.
   */
  static Node evaluateBagMap(TNode n);
  /**
   * @param n has the form (bag.all p A) where A is a constant bag
   * @return (= (bag.filter p A) A), which rewriting evaluates. For
   * p = (lambda ((x Int)) (> x 0)):
   *   (bag.all p (bag.union_disjoint (bag 1 2) (bag 3 1)))
   *   = (= (bag.filter p (bag.union_disjoint (bag 1 2) (bag 3 1)))
   *        (bag.union_disjoint (bag 1 2) (bag 3 1)))
   *   = true
   */
  static Node evaluateBagAll(TNode n);
  /**
   * @param n has the form (bag.some p A) where A is a constant bag
   * @return (not (= (bag.filter p A) (as bag.empty (Bag T)))), which rewriting
   * evaluates. For p = (lambda ((x Int)) (> x 2)):
   *   (bag.some p (bag.union_disjoint (bag 1 2) (bag 3 1)))
   *   = (not (= (bag.filter p (bag.union_disjoint (bag 1 2) (bag 3 1)))
   *             (as bag.empty (Bag Int))))
   *   = true
   */
  static Node evaluateBagSome(TNode n);
};
}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__BAGS__UTILS_H */
