/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Elimination of witness terms from instantiations.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__QUANTIFIERS__PREPROCESS_ELIM_WITNESS_CONVERTER_H
#define CVC5__THEORY__QUANTIFIERS__PREPROCESS_ELIM_WITNESS_CONVERTER_H

#include "expr/elim_witness_converter.h"
#include "theory/valuation.h"

namespace cvc5::internal {
namespace theory {
namespace quantifiers {

/**
 * A class for eliminating witness terms. We require overriding the method of
 * the base class to ensure that quantified formulas have been run through
 * theory preprocessing. This ensures that the skolem variables introduced
 * align exactly with the quantified formula we will assert in the lemma that
 * states that the witness exists.
 */
class PreprocessElimWitnessNodeConverter : public ElimWitnessNodeConverter
{
 public:
  PreprocessElimWitnessNodeConverter(Env& env, Valuation& val)
      : ElimWitnessNodeConverter(env), d_val(val)
  {
  }
  /**
   * Get the normal form for quantified formula q, which must perform theory
   * preprocessing.
   */
  Node getNormalFormFor(const Node& q) override
  {
    return d_val.getPreprocessedTerm(q);
  }

 private:
  /** Reference to a valuation */
  Valuation& d_val;
};

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__QUANTIFIERS__PREPROCESS_ELIM_WITNESS_CONVERTER_H */
