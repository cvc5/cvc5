/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Solver for the theory of bags.
 */

#include "context/cdhashmap.h"
#include "context/cdhashset.h"
#include "cvc5_private.h"
#include "smt/env_obj.h"

#ifndef CVC5__THEORY__BAG__SOLVER_H
#define CVC5__THEORY__BAG__SOLVER_H

#include "theory/bags/inference_generator.h"

namespace cvc5::internal {
namespace theory {

class TheoryModel;

namespace bags {

class FoldSolver;
class InferenceManager;
class SolverState;
class TermRegistry;

/** The solver for the theory of bags
 *
 */
class BagSolver : protected EnvObj
{
 public:
  BagSolver(Env& env, SolverState& s, InferenceManager& im, FoldSolver& fold);
  ~BagSolver();

  /**
   * apply inference rules for basic bag operators without quantifiers:
   * BAG_MAKE, BAG_UNION_DISJOINT, BAG_UNION_MAX, BAG_INTER_MIN,
   * BAG_DIFFERENCE_SUBTRACT, BAG_DIFFERENCE_REMOVE, BAG_SETOF
   */
  void checkBasicOperations();

  /**
   * apply inference rules for operators with quantifiers:
   * BAG_MAP
   */
  void checkQuantifiedOperations();

  /**
   * apply the inference rules of the fold solver for BAG_FOLD, and for the
   * sums BAG_CARD and BAG_MAP reduce to
   */
  void checkFold();

  /** Forget the terms the rules of bag.map skipped in the last check. */
  void reset();
  /** Did the rules of bag.map skip a term in the last check? */
  bool needsCheckLastEffort() const;
  /**
   * The rules of bag.map skip a term y of (bag.map f A) that does not occur
   * in it. If an element of A maps to y in the candidate model m, the rules
   * are applied to y.
   *
   * Then every map n is compared with the model: if the value of n is not the
   * map of the value of its bag, all rules of n are applied, now and in later
   * checks (see mapAgreesWithModel). If two disequal bags have one value in
   * the model, all rules of every map are applied.
   */
  void checkLastCall(TheoryModel* m);
  /**
   * Did the last checkLastCall find a map whose value in the model is wrong?
   * If it also sent nothing new, the model cannot be reported.
   */
  bool hasMapMismatch() const;

  /**
   * apply inference rules for BAG_MAKE terms.
   * For each term (bag x c) that is neither equal nor disequal to the empty
   * bag, we do a split using the following lemma:
   * (or
   *   (and (<  c 1) (= (bag x c) (as bag.empty (Bag E))))
   *   (and (>= c 1) (not (= (bag x c) (as bag.empty (Bag E))))
   * where (Bag E) is the type of the bag term
   * @return true if a new lemma was successfully sent.
   */
  bool checkBagMake();

 private:
  /**
   * @return true if bag, a representative when this check started, still is.
   *
   * The loops over the bags of SolverState send lemmas right away, and the
   * terms of a lemma join the equality engine when it is sent. A new term can
   * merge two classes by congruence: given (= B1 B2), a lemma term
   * (bag.filter p B1) joins the class of (bag.filter p B2), and either term
   * may become the representative. The loops skip a bag that is no longer a
   * representative: the lemma ends this round, and the next full effort check
   * sees the merged class.
   */
  bool isRepresentative(const Node& bag) const;
  /** apply inference rules for empty bags */
  void checkEmpty(const Node& n);

  /**
   * apply inference rules for BAG_MAKE operator.
   * Example: Suppose n = (bag x c), and we have two count terms (bag.count x n)
   * and (bag.count y n).
   * This function will add inferences for the count terms as documented in
   * InferenceGenerator::bagMake.
   * Note that element y may not be in bag n. See the documentation of
   * SolverState::getElements.
   */
  void checkBagMake(const Node& n);
  /**
   * @param n is a bag that has the form (op A B)
   * @return the set union of known elements in (op A B) , A, and B.
   */
  std::set<Node> getElementsForBinaryOperator(const Node& n);
  /** apply inference rules for union disjoint */
  void checkUnionDisjoint(const Node& n);
  /** apply inference rules for union max */
  void checkUnionMax(const Node& n);
  /** apply inference rules for intersection_min operator */
  void checkIntersectionMin(const Node& n);
  /** apply inference rules for difference subtract */
  void checkDifferenceSubtract(const Node& n);
  /** apply inference rules for difference remove */
  void checkDifferenceRemove(const Node& n);
  /** apply inference rules for duplicate removal operator */
  void checkSetof(Node n);
  /** apply non negative constraints for multiplicities */
  void checkNonNegativeCountTerms(const Node& bag, const Node& element);
  /** apply inference rules for disequal bag terms */
  void checkDisequalBagTerms();
  /** apply inference rules for map operator */
  void checkMap(Node n);
  /**
   * Is it decided that e occurs in bag? If it is not decided, this splits on
   * (>= (bag.count e bag) 1), preferring that e does not occur, and returns
   * false. The rules of bag.map use this, so that they make new terms only
   * for the terms that occur in a bag, not for every term that has a
   * multiplicity in it.
   */
  bool isMember(const Node& e, const Node& bag);
  /**
   * Should the rule that maps an element x of A to n = (bag.map f A) be
   * applied to x now? It is not if x is itself the image (f x0) of an
   * element under n, which happens when the elements of n occur in A again,
   * as under (= B (bag.map f (bag.filter p B))). Applying the rule to such
   * terms at once gives x, (f x), (f (f x)), ... without end, even when they
   * are all equal. They are checked against the model in the last call.
   */
  bool usesMapUpElement(const Node& n, const Node& x);
  /**
   * Should the rules of n = (bag.map f A) be applied to y, an element of the
   * class of n? They are if y occurs in n, or if a last call found an element
   * of A that maps to y.
   */
  bool usesMapElement(const Node& n, const Node& mapSkolem, const Node& y);
  /** apply inference rules for filter operator */
  void checkFilter(Node n);
  /** apply inference rules for product operator */
  void checkProduct(Node n);
  /**
   * Split on (<= (bag.count e bag) 1), preferring that it holds, for an
   * element e of an argument of table.product.
   */
  void preferSingleOccurrence(const Node& bag, const Node& e);
  /** apply inference rules for join operator */
  void checkJoin(Node n);
  /** apply inference rules for group operator */
  void checkGroup(Node n);

  /** The solver state object */
  SolverState& d_state;
  /** The inference generator object*/
  InferenceGenerator d_ig;
  /** Reference to the inference manager for the theory of bags */
  InferenceManager& d_im;
  /** The solver for folds, which also gives the multiplicities of bag.map */
  FoldSolver& d_fold;

  /**
   * a map where the keys are nodes of the form (bag.map f A)
   * where f is a function (-> E T), A a bag of type (Bag E),
   * and values are maps where keys are elements y's of (bag.map f A)
   * and values are pairs <uf, preImageSize> such that
   * uf is an uninterpreted function Int -> E represents the and
   * preImageSize is the cardinality of the distinct elements in A that are
   * mapped to each y
   *
   */
  using BagElementsMap = context::CDHashMap<
      Node,
      std::shared_ptr<context::CDHashMap<Node, std::pair<Node, Node>>>>;
  BagElementsMap d_mapCache;
  /** The atoms (<= (bag.count e A) 1) that preferSingleOccurrence split on */
  context::CDHashSet<Node> d_singleOccurrence;
  /**
   * The pairs (SEXPR n y) of a term n = (bag.map f A) and a term y that the
   * rules of n are applied to although y does not occur in n.
   */
  context::CDHashSet<Node> d_forcedMapElements;
  /**
   * The pairs (SEXPR n t) of a term n = (bag.map f A) and the term t = (f x)
   * that the rules of n built for an element x of A.
   */
  context::CDHashSet<Node> d_mapUpImages;
  /**
   * The pairs (SEXPR n x) for which a last call found that the image of x is
   * missing in n: the rule is applied to x although x is an image under n.
   */
  context::CDHashSet<Node> d_forcedMapUp;
  /**
   * Is the value of n = (bag.map f A) in the model m the map of the value of A?
   * For A = (bag.union_disjoint (bag a 2) (bag b 1)) in m, the value of n must
   * have the value of (f a) twice and the value of (f b) once. True if one of
   * the values is not a constant, or if f computes with bags.
   */
  bool mapAgreesWithModel(TheoryModel* m, const Node& n);
  /**
   * The maps whose rules apply to every term, as without --bags-map-members,
   * since a last call found their value wrong in the model.
   */
  context::CDHashSet<Node> d_fullMaps;
  /** Were the rules of a map restricted to members in this check? */
  bool d_restrictedMaps;
  /** Did the last call find a map whose value is wrong in the model? */
  bool d_mapMismatch;
  /** The pairs of n and x that usesMapUpElement skipped in this check */
  std::vector<std::pair<Node, Node>> d_skippedMapUp;
  /** The pairs of n and y that the rules of bag.map skipped in this check */
  std::vector<std::pair<Node, Node>> d_skippedMapElements;

  /** Commonly used constants */
  Node d_true;
  Node d_false;
  Node d_zero;
  Node d_one;
}; /* class BagSolver */

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__BAG__SOLVER_H */
