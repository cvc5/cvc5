/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The care pair argument callback.
 */

#include "theory/care_pair_argument_callback.h"

#include "util/resource_manager.h"

namespace cvc5::internal {
namespace theory {

CarePairArgumentCallback::CarePairArgumentCallback(Theory& t) : d_theory(t) {}

bool CarePairArgumentCallback::considerPath(TNode a, TNode b)
{
  // Computing the care graph can take longer than the time or resource limit,
  // so we stop exploring paths once the limit is reached. The care graph is
  // then incomplete, but CombinationCareGraph::combineTheories sends no splits
  // for it and TheoryEngine::check interrupts.
  if (d_theory.resourceManager()->out())
  {
    return false;
  }
  // builtin cases for when a is clearly equal/disequal to b
  if (a == b)
  {
    return true;
  }
  if (a.isConst() && b.isConst())
  {
    return false;
  }
  // interested in finding pairs that are not disequal
  return !d_theory.areCareDisequal(a, b);
}

void CarePairArgumentCallback::processData(TNode fa, TNode fb)
{
  d_theory.processCarePairArgs(fa, fb);
}

}  // namespace theory
}  // namespace cvc5::internal
