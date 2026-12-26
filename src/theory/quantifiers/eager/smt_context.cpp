/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The logical context: the eager E-matching core.
 *
 * Ported from Z3: src/smt/smt_context.cpp, src/smt/smt_internalizer.cpp.
 * Z3 is Copyright (c) Microsoft Corporation and licensed under the MIT
 * License, see licenses/z3-LICENSE.
 */

#include "theory/quantifiers/eager/smt_context.h"

#include "theory/quantifiers/eager/quantifier_manager.h"
#include "util/resource_manager.h"

namespace cvc5::internal {
namespace theory::quantifiers::eager {

void SmtContext::notifyMerge(ENode* r1, ENode* r2)
{
  // Relevancy must be propagated to the rest of the equivalence class, to
  // maintain the invariant on the parent lists of enodes.
  d_prop.notifyRelevancyMerge(r1->getExpr(), r2->getExpr());
  d_qmanager.notifyMerge(r1, r2);
}

void SmtContext::notifyRelevant(TNode n)
{
  if (!isApp(n))
  {
    return;
  }
  if (d_egraph.eInternalized(n))
  {
    d_qmanager.notifyRelevant(d_egraph.getENode(n));
  }
}

bool SmtContext::getCancelFlag()
{
  if (!resourceManager()->out())
  {
    return false;
  }
  d_resourceOut = true;
  return true;
}

bool SmtContext::resourceLimitsExceeded()
{
  if (d_searching && d_resourceOut)
  {
    return true;
  }
  return getCancelFlag();
}

}  // namespace theory::quantifiers::eager
}  // namespace cvc5::internal
