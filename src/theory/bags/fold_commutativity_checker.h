/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Check that the function of each fold ignores the order of the elements.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__BAGS__FOLD_COMMUTATIVITY_CHECKER_H
#define CVC5__THEORY__BAGS__FOLD_COMMUTATIVITY_CHECKER_H

#include <unordered_set>

#include "expr/node.h"
#include "smt/env_obj.h"

namespace cvc5::internal {
namespace theory {
namespace bags {

/**
 * bag.fold, set.fold, table.aggr and rel.aggr combine the elements in an
 * unspecified order, so their function f must not depend on it:
 *
 *   (f x (f y r)) = (f y (f x r))   for all x, y and r.
 *
 * For table.aggr and rel.aggr, x and y are elements of the same group, i.e.
 * they agree on the grouped columns. This class checks every fold of a
 * formula, and throws a LogicException if it cannot show the equality, e.g.
 *
 *   (bag.fold (lambda ((x Int) (r Int)) (+ x r)) 0 A)   ; accepted
 *   (bag.fold (lambda ((x Int) (r Int)) (- x r)) 0 A)   ; error
 *
 * Common functions are recognized syntactically:
 *
 *   (lambda ((x Int) (r Int)) (+ r 1))             ; ignores x (COUNT)
 *   (lambda ((x Int) (r Int)) (+ x r))             ; an associative and
 *                                                  ; commutative operator (SUM)
 *   (lambda ((x Int) (r Int)) (ite (< x r) x r))   ; a minimum or maximum
 *
 * Otherwise the rewriter, or else a subsolver, has to show the equality. Each
 * function is checked once.
 */
class FoldCommutativityChecker : protected EnvObj
{
 public:
  FoldCommutativityChecker(Env& env);
  /**
   * @param n A formula, whose defined functions may not be expanded yet
   * @throw LogicException if the function of a fold in n is not shown to
   * ignore the order of the elements
   */
  void check(const Node& n);

 private:
  /**
   * @param fold A term of kind BAG_FOLD, SET_FOLD, TABLE_AGGREGATE or
   * RELATION_AGGREGATE
   * @throw LogicException if its function is not shown to ignore the order of
   * the elements
   */
  void checkFunction(const Node& fold);
  /** The functions already checked, with the operator of an aggregate */
  std::unordered_set<Node> d_checked;
};

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__BAGS__FOLD_COMMUTATIVITY_CHECKER_H */
