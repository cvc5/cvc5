/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Temporary definitions for parts of the eager E-matching core that have
 * yet to land. The module remains disabled until all are implemented.
 */

#include "base/check.h"
#include "theory/quantifiers/eager/prop_core.h"

namespace cvc5::internal {
namespace theory::quantifiers::eager {

// Remove these stubs when prop_core.cpp lands.
SatValue PropCore::findAssignment(TNode) const { Unreachable(); }

void PropCore::notifyRelevant(TNode) { Unreachable(); }

}  // namespace theory::quantifiers::eager
}  // namespace cvc5::internal
