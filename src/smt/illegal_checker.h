/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Utility for checking for illegal inputs
 */

#include "cvc5_private.h"

#ifndef __CVC5__THEORY__ILLEGAL_CHECKER_H
#define __CVC5__THEORY__ILLEGAL_CHECKER_H

#include <cvc5/cvc5_types.h>

#include <unordered_set>

#include "context/cdhashset.h"
#include "expr/node.h"
#include "smt/assertions.h"
#include "smt/env_obj.h"

namespace cvc5::internal {
namespace smt {

/**
 * A utility for determining whether inputs to the solver engine are illegal.
 */
class IllegalChecker : protected EnvObj
{
 public:
  /**
   * @param e The environment
   * @param isInternalSubsolver Whether the assertions are those of an internal
   * subsolver (see SolverEngine::isInternalSubsolver), whose folds are not
   * checked: they come from the input of its parent solver, which checks them,
   * or from reductions, e.g. of table.aggr to bag.fold over its groups.
   */
  IllegalChecker(Env& e, bool isInternalSubsolver);
  /**
   * Check whether the given assertions are legal. We check only the new
   * assertions in the assertion list of as, in a user-context-dependent manner.
   */
  void checkAssertions(Assertions& as);

 private:
  /** The assertions we have visited (user-context dependent) */
  context::CDHashSet<Node> d_visited;
  /** The terms visited by checkFunctionTerms (user-context dependent) */
  context::CDHashSet<Node> d_visitedFun;
  /** The illegal kinds that cannot appear in assertions */
  std::unordered_set<Kind, kind::KindHashFunction> d_illegalKinds;
  /**
   * Illegal types. We only require adding atomic types (e.g. RoundingMode)
   * to this set, as their kind is TYPE_CONSTANT, which cannot be excluded.
   */
  std::unordered_set<TypeNode> d_illegalTypes;
  /** The index up to the index in the assertions we have checked */
  context::CDO<size_t> d_assertionIndex;
  /**
   * Whether to check that the function of each bag.fold, set.fold, table.aggr
   * and rel.aggr ignores the order of the elements, see
   * theory::bags::BagsUtils::checkOrderIndependence.
   */
  bool d_checkFolds;
  /**
   * The functions f of the folds already checked, or (SEXPR op f) for an
   * aggregate with operator op (user-context dependent).
   */
  context::CDHashSet<Node> d_checkedFolds;
  /**
   * Check internal, which traverses the term to look for illegal
   * terms.
   */
  Kind checkInternal(TNode n);
  /**
   * Check that the function of fold ignores the order of the elements.
   * @param fold A term of kind BAG_FOLD, SET_FOLD, TABLE_AGGREGATE or
   * RELATION_AGGREGATE
   * @throw LogicException if this is not shown
   */
  void checkFold(TNode fold);
  /**
   * Check that defined functions (and functions in general, up to the
   * internal uses for synthesis noted in the implementation) occur only as
   * operators of applications in n, and throw a logic exception otherwise. This
   * is called in logics that are not higher-order. Note it does not suffice to
   * rely on the theory solvers for this, since function terms may be eliminated
   * by rewriting beforehand, e.g. (set.map f (set.singleton t)) where f is a
   * defined function.
   */
  void checkFunctionTerms(TNode n);
};

}  // namespace smt
}  // namespace cvc5::internal

#endif /* __CVC5__THEORY__ILLEGAL_CHECKER_H */
