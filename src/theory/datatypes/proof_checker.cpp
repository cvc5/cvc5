/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Implementation of datatypes proof checker.
 */

#include "theory/datatypes/proof_checker.h"

#include "theory/datatypes/theory_datatypes_utils.h"

namespace cvc5::internal {
namespace theory {
namespace datatypes {

DatatypesProofRuleChecker::DatatypesProofRuleChecker(NodeManager* nm)
    : ProofRuleChecker(nm)
{
}

void DatatypesProofRuleChecker::registerTo(ProofChecker* pc)
{
  pc->registerChecker(ProofRule::DT_SPLIT, this);
  pc->registerChecker(ProofRule::DT_INST, this);
}

Node DatatypesProofRuleChecker::checkInternal(
    ProofRule id,
    CVC5_UNUSED const std::vector<Node>& children,
    const std::vector<Node>& args)
{
  if (id == ProofRule::DT_SPLIT)
  {
    Assert(children.empty());
    Assert(args.size() == 1);
    TypeNode tn = args[0].getType();
    if (!tn.isDatatype())
    {
      return Node::null();
    }
    const DType& dt = tn.getDType();
    return utils::mkSplit(args[0], dt);
  }
  else if (id == ProofRule::DT_INST)
  {
    Assert(children.empty());
    Assert(args.size() == 1);
    const Node& eq = args[0];
    if (eq.getKind() != Kind::EQUAL || eq[1].getKind() != Kind::EQUAL)
    {
      return Node::null();
    }
    if (utils::mkDtInst(eq[0], eq[1][0]) != eq)
    {
      return Node::null();
    }
    return eq;
  }
  // no rule
  return Node::null();
}

}  // namespace datatypes
}  // namespace theory
}  // namespace cvc5::internal
