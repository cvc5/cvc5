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

#include <exception>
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
  IllegalChecker(Env& e);
  /**
   * Check new assertions and throw the first legality error in the active
   * user context, if any.
   */
  void checkAssertions(const Assertions& as);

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
  /** The first legality error in the active user context. */
  context::CDO<std::exception_ptr> d_illegalAssertionError;
  /** Scan unchecked assertions, throwing on the first illegal assertion. */
  void checkAssertionsInternal(const Assertions& as);
  /**
   * Check internal, which traverses the term to look for illegal
   * terms.
   */
  Kind checkInternal(TNode n);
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
