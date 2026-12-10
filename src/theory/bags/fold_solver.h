/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Solver for bag.fold, and for the sums bag.card and bag.map reduce to.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__BAGS__FOLD_SOLVER_H
#define CVC5__THEORY__BAGS__FOLD_SOLVER_H

#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "context/cdhashset.h"
#include "context/cdlist.h"
#include "expr/node.h"
#include "smt/env_obj.h"
#include "theory/inference_id.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace theory {

class TheoryModel;

namespace bags {

class InferenceManager;
class SolverState;

/**
 * A quantifier-free solver for folds over bags.
 *
 * A sum is a fold whose step adds a weight of the element:
 *
 *   (bag.fold (lambda ((x E) (r Int)) (+ r (w x))) 0 A)
 *
 * It is written sum(w, A) below. Two other operators are sums:
 *
 *   (bag.card A)                 = sum((lambda ((x E)) 1), A)
 *   (bag.count y (bag.map f A))  = sum((lambda ((x E)) (ite (= (f x) y) 1 0)),
 * A)
 *
 * The solver has three kinds of lemmas.
 *
 * (1) A fold distributes over the operators that build its bag. For a sum:
 *
 *   sum(w, (bag.union_disjoint A B)) = sum(w, A) + sum(w, B)
 *   sum(w, (bag.filter p A))         = sum((lambda ((x E)) (ite (p x) (w x)
 * 0)), A) sum(w, (bag.map g A))            = sum((lambda ((x E)) (w (g x))), A)
 *
 * (2) A negative combination of sums has a witness. If
 *
 *   (< (- sum(w1, A) sum(w2, A)) 0)
 *
 * then some element k of A has (< (- (w1 k) (w2 k)) 0). The solver refutes
 * that locally whenever (<= (w2 x) (w1 x)) holds for every x, which proves
 * (>= sum(w1, A) sum(w2, A)) with no quantifier.
 *
 * (3) At last call, each fold is compared with its value on the bag of the
 * candidate model, and only a fold that differs gets a lemma:
 *
 * - A known element e of A is taken out of the sum:
 *     sum(w, A) = (+ (* (w e) (bag.count e A)) sum(w', A))
 *   where w' is w, but zero for e.
 * - A known element that adds nothing in the model, but could, is tried
 *   before a new element is asked for. For the weight above and an element
 *   e of A, this is a split on (= (f e) y).
 * - The combinations for (2) are chosen so that the model violates them and
 *   the known elements do not.
 * - A fold that is not a sum is fixed by its steps, or by splitting on
 *   whether its bag has exactly the elements of the model.
 */
class FoldSolver : protected EnvObj
{
 public:
  FoldSolver(Env& env, SolverState& s, InferenceManager& im);
  ~FoldSolver();

  /** Forget the folds of the previous full effort check. */
  void reset();
  /**
   * Register n = (bag.fold f t A), which preprocessing replaces by the skolem
   * this returns. The skolem purifies term, or n if term is null.
   */
  Node registerFold(Node n, Node term = Node::null());
  /**
   * The term t with each (bag.fold f t A) that is not inside a lambda
   * replaced by its skolem, as preprocessing does for the terms of lemmas.
   * The solver applies this to the terms it builds from a function of
   * bag.map or bag.filter and an element, so that they are the terms the
   * equality engine has.
   */
  Node purify(const Node& t);
  /**
   * The multiplicity of y in n = (bag.map f A), as a sum over A:
   *
   *   sum((lambda ((x E)) (ite (= (f x) y) 1 0)), A)
   *
   * @return the integer skolem that stands for the sum
   */
  Node mkMapCount(Node n, Node y);
  /** Send the lemmas of kind (1) for the registered folds. */
  void checkFull();
  /** Send lemmas of kinds (2) and (3) against the candidate model m. */
  void checkLastCall(TheoryModel* m);
  /** Is there a fold to check at last call? */
  bool needsCheckLastEffort() const;

 private:
  /** Lemmas of kind (1) are not chained deeper than this. */
  static constexpr uint32_t s_maxDepth = 24;
  /** A fold over (bag x c) is written out for constants c up to this. */
  static constexpr uint32_t s_maxUnfold = 32;
  /** The number of steps to evaluate a fold on a bag of the model. */
  static constexpr uint32_t s_maxEvalSteps = 4096;
  /** The number of known elements that suggest the coefficients of a sum. */
  static constexpr size_t s_maxDirections = 8;
  /**
   * The number of multiplicities of an element for which a sum is stated
   * linearly, before the product of weight and multiplicity is used.
   */
  static constexpr size_t s_maxFixedCounts = 3;
  /** The number of step lemmas of one last call, per fold. */
  static constexpr size_t s_maxStepLemmas = 4;
  /** The number of known elements tried for one sum in one last call. */
  static constexpr size_t s_maxReuse = 4;
  /**
   * Two sums are related if their weights have parameters in common. The
   * subterms of the terms equal to a parameter count too, up to this depth.
   */
  static constexpr size_t s_maxSignatureDepth = 3;
  /** The time limit, in milliseconds, of a subsolver that classifies a step. */
  static constexpr unsigned long s_subsolverTimeout = 2000;
  /** A fold, or a sum, that the solver reasons about. */
  struct Agg
  {
    /** The term for its value: a fold term or a skolem. */
    Node d_val;
    /** The bag it ranges over. */
    Node d_bag;
    /** Is it a sum? */
    bool d_isSum;
    /** The weight (lambda ((x E)) (w x)) of a sum, else the step function. */
    Node d_fun;
    /** The initial value of a fold that is not a sum. */
    Node d_init;
    /** The number of lemmas of kind (1) between it and a registered fold. */
    uint32_t d_depth;
    /**
     * If this is what is left of a sum after known elements were taken out
     * of it, the weight of that sum.
     */
    Node d_origin;
    /** In that case, the value term of that sum. */
    Node d_root;
    /**
     * If the step of this fold is (ite (guard x) (h (g x) r) r), where h is
     * commutative, associative and idempotent, as min and max are: the
     * lambdas h, g and guard.
     */
    Node d_combine;
    Node d_part;
    Node d_guard;
  };
  /** The known elements taken out of a sum, in the order they were met. */
  struct Peel
  {
    std::vector<Node> d_elements;
    std::unordered_set<Node> d_known;
    /** d_rests[j] is the sum without d_elements[0..j] */
    std::vector<Node> d_rests;
    /** d_weights[j] is the weight of d_elements[j] in d_rests[j-1] */
    std::vector<Node> d_weights;
    /**
     * d_lemmas[j] is (= d_rests[j-1] (+ (* d_weights[j] count) d_rests[j])),
     * or null if the product is not linear and was not needed yet.
     */
    std::vector<Node> d_lemmas;
    /**
     * d_fixed[j] has the multiplicities c of d_elements[j] for which the
     * lemma above was sent with c for count, under the premise (= count c).
     */
    std::vector<std::set<Node>> d_fixed;
  };
  /** The elements of a bag in the candidate model, with multiplicities. */
  struct BagModel
  {
    /** Maps the value of an element to a term for it. */
    std::map<Node, Node> d_terms;
    /** Maps the value of an element to its multiplicity. */
    std::map<Node, Rational> d_counts;
  };

  //------------------------------------------------------------ functions
  /** The variable that stands for an element of type tn in a weight. */
  Node getElementVar(const TypeNode& tn);
  /** A second variable of type tn, for an element of another bag. */
  Node getSecondElementVar(const TypeNode& tn);
  /** The variable that stands for the accumulator of type tn in a step. */
  Node getAccVar(const TypeNode& tn);
  /** A second variable of type tn, for an operation on accumulators. */
  Node getSecondAccVar(const TypeNode& tn);
  /** (f x), beta-reduced when f is a lambda. */
  Node apply(const Node& f, const Node& x);
  /** (f x r), beta-reduced when f is a lambda. */
  Node apply(const Node& f, const Node& x, const Node& r);
  /** The lambda over the element variable with the given body. */
  Node mkWeight(const TypeNode& elementType, const Node& body);
  /** The lambda over the element and accumulator variables. */
  Node mkStep(const TypeNode& elementType,
              const TypeNode& accType,
              const Node& body);
  /**
   * If f is (lambda ((x E) (r Int)) (+ r (w x))), where w does not mention r,
   * returns (lambda ((x E)) (w x)), and the null node otherwise.
   */
  Node getWeightOfStep(const Node& f);
  /** Are the values of the weight w never negative, as far as its form shows?
   */
  bool isNonNegative(const Node& w);
  /** (op t) for a selector or tester op, pushed below the ite terms of t. */
  Node liftIte(const Node& op, const Node& t);
  /**
   * If f builds a tuple whose i-th component reads only the element and the
   * i-th component of the accumulator, returns the step functions of the
   * components, and an empty vector otherwise. For example
   *
   *   (lambda ((x E) (r (Tuple Int Int)))
   *     (tuple (+ ((_ tuple.select 0) r) 1) (max (g x) ((_ tuple.select 1)
   * r))))
   *
   * has the components (lambda ((x E) (r Int)) (+ r 1)) and
   * (lambda ((x E) (r Int)) (max (g x) r)).
   */
  const std::vector<Node>& getComponentsOfStep(const Node& f);
  /** Does the formula hold for all values of its free symbols? */
  bool isValid(const Node& formula);
  /** A step over (Nullable Int) or (Nullable Real) that adds a weight. */
  struct NullableSum
  {
    /**
     * Does (f x (nullable.some v)) = (nullable.some (+ v (w x))) hold?
     * SQL's SUM and COUNT have this form.
     */
    bool d_isSum;
    /** The weight (lambda ((x E)) (w x)) */
    Node d_weight;
    /**
     * Does (f x nullable.null) either stay null with (w x) = 0, or become
     * (nullable.some (w x))? Then the fold from null is the sum of the weights
     * if some element starts it, and null otherwise.
     */
    bool d_fromNull;
    /** (lambda ((x E)) (ite (nullable.is_some (f x nullable.null)) 1 0)) */
    Node d_starts;
  };
  const NullableSum& getNullableSumOfStep(const Node& f);
  /** A step (h (g x) r) with h commutative, associative and idempotent. */
  struct Semilattice
  {
    bool d_isSemilattice;
    /** (lambda ((a T) (r T)) (h a r)) */
    Node d_combine;
    /** (lambda ((x E)) (g x)) */
    Node d_part;
  };
  /**
   * Whether f is (lambda ((x E) (r T)) (h (g x) r)) for such an h, as in
   *   (lambda ((x E) (r Int)) (ite (< (g x) r) (g x) r))
   * where h is min.
   */
  const Semilattice& getSemilatticeOfStep(const Node& f);
  /**
   * The skolem of the fold of bag from init with the step
   * (lambda ((x E) (r T)) (ite (guard x) (h (g x) r) r)).
   */
  Node mkSemilatticeFold(const Node& h,
                         const Node& g,
                         const Node& guard,
                         const Node& init,
                         const Node& bag,
                         uint32_t depth);
  /**
   * A term equal to (bag.fold f init bag), built from the skolems of sums and
   * of folds that become folds of this check.
   */
  Node mkFoldValue(const Node& f,
                   const Node& init,
                   const Node& bag,
                   uint32_t depth);

  //------------------------------------------------------------ folds
  /** The skolem of sum(w, bag), which becomes known to the solver. */
  Node mkSum(const Node& w, const Node& bag, uint32_t depth);
  /** The skolem of (bag.fold f init bag), which becomes known to the solver. */
  Node mkFold(const Node& f, const Node& init, const Node& bag, uint32_t depth);
  /**
   * The term t with each subterm that is a term of the equality engine
   * replaced by the representative of its class. The equalities between the
   * replaced subterms and their representatives are added to eqs.
   */
  Node canonize(const Node& t, std::vector<Node>& eqs);
  /** Make the fold with value val one of the folds of this check. */
  void activate(const Node& val);
  /**
   * Record that a lemma of kind (1) gives the i-th fold of this check in
   * terms of the folds with the value terms parts.
   */
  void setDistributed(size_t i, const std::vector<Node>& parts);
  /**
   * Does the term u, of the class of the bag of the i-th fold of this check,
   * contain the bag of a fold that was distributed to reach that fold? Under
   * the constraint (= B (bag.map g (bag.filter p B))), a fold over B is
   * distributed over the map once, which gives a fold over B again, and this
   * holds for that second fold.
   */
  bool isCyclic(size_t i, const Node& u);
  /**
   * The weight body w as a combination of simpler weights: the terms t_j and
   * coefficients c_j with w = (+ (* c_1 t_1) ... (* c_n t_n)). For example
   *   (ite (p x) (+ (g x) 5) 0)
   * gives (ite (p x) (g x) 0) with coefficient 1 and (ite (p x) 1 0) with
   * coefficient 5.
   */
  void getLinearParts(const Node& w,
                      const Rational& coeff,
                      std::vector<Node>& conds,
                      std::map<Node, Rational>& parts);
  /**
   * Send the lemma that splits the i-th fold of this check, a sum, by
   * getLinearParts:
   *   sum((+ (g x) 1), A) = sum((g x), A) + sum(1, A)
   * @return false if the weight has one part
   */
  bool expandLinear(size_t i);
  /** Compute the folds of this check, sending the lemmas of kind (1). */
  void computeActive();
  /** Send the lemmas of kind (1) for the i-th fold of this check. */
  void expand(size_t i);
  /**
   * The i-th fold of this check is not distributed: the last call checks it
   * against the model. Make its bag a term of the equality engine, and let
   * what is left of a sum after its known elements stand for it.
   */
  void expandLeaf(size_t i);
  /**
   * Send a lemma of kind (1) for the i-th fold of this check, a sum whose
   * bag is equal to the product u under the given premise. The lemma moves
   * a union, filter or map of one side of the product into the sum:
   *
   *   sum(w, (table.product (bag.union_disjoint A B) C))
   *     = sum(w, (table.product A C)) + sum(w, (table.product B C))
   *   sum(w, (table.product (bag.filter p A) C))
   *     = sum((ite (p (A's part of x)) (w x) 0), (table.product A C))
   *
   * @return false if neither side is built by such an operator
   */
  bool expandProduct(size_t i, const Node& u, const Node& premise);
  /**
   * Send a lemma of kind (1) for the i-th fold of this check, a sum whose
   * bag is equal to the product u under the given premise. The lemma writes
   * the sum as a sum over one argument of a sum over the other:
   *
   *   sum(w, (table.product A B))
   *     = sum((lambda ((x EA)) sum((lambda ((y EB)) (w (row of x and y))), B)),
   *           A)
   *
   * The inner sum is a bag.fold term in the weight of the outer one. It
   * becomes a sum of its own for each known element x of A.
   */
  void nestProduct(size_t i, const Node& u, const Node& premise);
  /** Buffer (=> premise conclusion), where premise may be null. */
  bool sendLemma(const Node& premise, const Node& conclusion, InferenceId id);

  //------------------------------------------------------------ last call
  /** The elements of the class of bag in the candidate model. */
  const BagModel& getBagModel(TheoryModel* m, const Node& bag);
  /**
   * The largest subterms of the body of the weight w that do not depend on
   * the element and are not constants. For
   * (lambda ((x E)) (ite (= (f x) y) 1 0)), where f is a lambda, this is y.
   */
  const std::vector<Node>& getParameters(const Node& w);
  /**
   * Add to signature the representative of the parameter t of a weight, and
   * those of the subterms of the terms that are equal to t. For a parameter d
   * with (= d (tuple 2 ((_ tuple.select 0) p))), this adds d and p, which
   * relates a sum with the parameter d to a sum with the parameter p.
   */
  void addToSignature(const Node& t, std::set<Node>& signature);
  /** Is the bag equal to a term (bag.setof A)? Its elements occur once. */
  bool isSet(const Node& bag);
  /**
   * What the element e of bag adds to a sum, where we is the weight of e:
   * (* we (bag.count e bag)), written so that it is linear when
   * isLinearWeight(we), or when isSet(bag), where it is
   * (ite (>= (bag.count e bag) 1) we 0).
   */
  Node mkElementContribution(const Node& we, const Node& e, const Node& bag);
  /**
   * If the weight w is zero for every element but a term c, because each
   * condition under which it is not zero has the conjunct (= x c), returns c,
   * and the null node otherwise. For example, c is y for
   *   (lambda ((x E)) (ite (and (= x y) (p x)) (g x) 0))
   */
  Node getOnlyElement(const Node& w);
  /**
   * Take the element e out of the sum with value term sum, which is not
   * itself what is left of another sum:
   *
   *   sum(w, A) = (* (w e) (bag.count e A)) + sum(w', A)
   *
   * where (w' x) is (ite (= x e) 0 (w x)). The lemma is buffered if the
   * product is linear.
   * @return true if the lemma was buffered
   */
  bool peel(const Node& sum, const Node& e);
  /**
   * The values of w other than zero, each with the conditions on the paths
   * of ite terms that lead to it.
   */
  void getLeaves(const Node& w,
                 std::vector<Node>& path,
                 std::map<Node, std::vector<Node>>& leaves);
  /**
   * The condition under which the weight w is not zero, as far as its form
   * shows: the disjunction of the conditions on the paths of ite terms that
   * lead to a value other than zero. For
   * (lambda ((x E)) (ite (p x) (g x) 0)), this is (p x).
   */
  Node getSupport(const Node& w);
  /** Is w built from constants with ite, + and *? */
  bool isLinearWeight(const Node& w);
  /** (* w count), written so that it is linear when isLinearWeight(w). */
  Node mkContribution(const Node& w, const Node& count);
  /** Check the sums whose bags have elements of type tn. */
  void checkSums(TheoryModel* m,
                 const TypeNode& tn,
                 const std::vector<size_t>& sums);
  /**
   * The lemmas that take the known elements out of a sum whose weights are
   * not built from constants, for the multiplicities of the elements in m,
   * and that were not sent yet:
   *   (=> (= (bag.count e A) c) (= sum(w, A) (+ (* c (w e)) sum(w', A))))
   * If sending is true, the caller sends them. Then an element that already
   * has such lemmas for two multiplicities gets the lemma with the product
   * (* (bag.count e A) (w e)) instead, which holds for every multiplicity.
   */
  std::vector<Node> getMissingPeels(TheoryModel* m,
                                    const Node& sum,
                                    bool sending);
  /**
   * Buffer the witness lemma for the combination (+ (* coeffs[i] sums[i]) ...)
   * of the given sums, where k is a fresh element:
   *
   *   (=> (< (+ (* c_i s_i) ...) 0)
   *       (< (+ (* c_i (contribution of k to s_i)) ...) 0))
   *
   * @return false if this lemma was already sent
   */
  bool sendWitnessLemma(const std::vector<size_t>& sums,
                        const std::vector<Rational>& coeffs);
  /** Is the condition false in the current context of the SAT solver? */
  bool isKnownFalse(const Node& cond);
  /**
   * For the i-th fold of this check, a sum that needs more than its known
   * elements add to it: split on the condition under which a known element
   * that adds nothing to it in the model does add to it, preferring that it
   * does. For sum((ite (= (f x) y) 1 0), A) and a known element e of A, this
   * is the split on (= (f e) y).
   * @return true if a split was buffered
   */
  bool sendReuseSplits(TheoryModel* m, size_t i);
  /** Check the folds that are not sums. */
  void checkFolds(TheoryModel* m, const std::vector<size_t>& folds);
  /** Buffer the split on (= bag e), where e lists the elements of bm. */
  bool sendCloseSplit(const Node& bag, const BagModel& bm);

  /** The state of the bags solver */
  SolverState& d_state;
  /** The inference manager */
  InferenceManager& d_im;
  /** Commonly used constants */
  Node d_zero;
  Node d_one;
  Node d_true;
  /** The variables for elements and accumulators, per type */
  std::map<TypeNode, Node> d_elementVars;
  std::map<TypeNode, Node> d_secondElementVars;
  std::map<TypeNode, Node> d_accVars;
  std::map<TypeNode, Node> d_secondAccVars;
  /** Every fold the solver made or met, by its value term */
  std::unordered_map<Node, Agg> d_aggInfo;
  /** The known elements taken out of each sum, by its value term */
  std::unordered_map<Node, Peel> d_peel;
  /** Cache of getWeightOfStep: a step function to its weight, or itself */
  std::unordered_map<Node, Node> d_stepWeight;
  /** Cache of getOnlyElement */
  std::unordered_map<Node, Node> d_onlyElement;
  /** Cache of getSupport */
  std::unordered_map<Node, Node> d_support;
  /** Cache of getParameters */
  std::unordered_map<Node, std::vector<Node>> d_parameters;
  /** Cache of isNonNegative */
  std::unordered_map<Node, bool> d_nonNegative;
  /** Cache of getComponentsOfStep */
  std::unordered_map<Node, std::vector<Node>> d_stepComponents;
  /** Cache of getSemilatticeOfStep */
  std::unordered_map<Node, Semilattice> d_stepSemilattice;
  /** Cache of getNullableSumOfStep */
  std::unordered_map<Node, NullableSum> d_stepNullable;
  /** The skolems of the registered fold terms */
  context::CDList<Node> d_foldSkolems;
  /** Maps the skolem of a registered fold term to the term */
  std::unordered_map<Node, Node> d_foldTerm;
  /** Cache of purify */
  std::unordered_map<Node, Node> d_purified;
  /** The sums made for bag.map, in this check */
  std::vector<Node> d_mapCounts;
  /** The value terms of the folds of this check */
  std::vector<Node> d_active;
  /** Maps a value term to its index in d_active */
  std::unordered_map<Node, size_t> d_activeIndex;
  /**
   * Is the i-th fold of this check distributed by a lemma of kind (1), and
   * not checked against the model in the last call?
   */
  std::vector<bool> d_distributed;
  /**
   * For the i-th fold of this check, the folds each lemma of kind (1) gives
   * it in terms of.
   */
  std::vector<std::vector<std::vector<Node>>> d_parts;
  /**
   * Maps the value term of a fold of this check to the bags of the folds
   * that were distributed to reach it.
   */
  std::unordered_map<Node, std::set<Node>> d_above;
  /**
   * Maps (SEXPR bag function init), after canonize, to the first fold of
   * this check with these, and to the equalities canonize used for it.
   */
  std::map<Node, std::pair<Node, std::vector<Node>>> d_congruent;
  /** Pairs of elements of a bag that have the same value in the model */
  std::vector<std::pair<Node, Node>> d_sameValue;
  /** The result of getMissingPeels for the folds of this check, by index */
  std::map<size_t, std::vector<Node>> d_missingPeels;
  /** The bags of the candidate model, per representative */
  std::map<Node, BagModel> d_bagModels;
  /** The lemmas sent, to send each only once */
  context::CDHashSet<Node> d_sent;
  /** Did the last call fail to repair a fold? */
  bool d_incomplete;
  /** Did the last call split on whether a known element adds to a sum? */
  bool d_reused;
};

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__BAGS__FOLD_SOLVER_H */
