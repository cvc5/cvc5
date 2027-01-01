/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of SubtypeElimConverterCallback.
 */

#include "expr/subtype_elim_node_converter.h"
#include "options/proof_options.h"
#include "options/smt_options.h"
#include "proof/proof_node_converter.h"
#include "proof/proof_node_manager.h"
#include "proof/subtype_elim_proof_converter.h"
#include "proof/trust_id.h"
#include "smt/proof_manager.h"
#include "test_smt.h"
#include "theory/arith/proof_checker.h"
#include "theory/builtin/proof_checker.h"
#include "util/rational.h"

using namespace cvc5;

namespace cvc5::internal {
namespace test {

class TestProofWhiteSubtypeElimConverter : public TestSmt
{
};

namespace {

void collectNodes(const std::shared_ptr<ProofNode>& pn,
                  std::vector<std::shared_ptr<ProofNode>>& nodes)
{
  nodes.push_back(pn);
  for (const std::shared_ptr<ProofNode>& child : pn->getChildren())
  {
    collectNodes(child, nodes);
  }
}

}  // namespace

TEST_F(TestProofWhiteSubtypeElimConverter, macro_arith_scale_sum_ub)
{
  Options opts;
  opts.write_smt().proofMode = options::ProofMode::FULL;
  opts.write_smt().produceProofs = true;
  Env env(d_nodeManager.get(), &opts);
  smt::PfManager pfm(env);
  env.finishInit(&pfm);

  NodeManager* nm = env.getNodeManager();
  ProofNodeManager* pnm = env.getProofNodeManager();
  theory::builtin::BuiltinProofRuleChecker btchecker(
      nm, env.getRewriter(), env);
  btchecker.registerTo(pnm->getChecker());
  theory::arith::ArithProofRuleChecker achecker(nm);
  achecker.registerTo(pnm->getChecker());
  TypeNode intType = nm->integerType();
  Node x = nm->mkVar("x", intType);
  Node y = nm->mkVar("y", intType);

  Node zero = nm->mkConstInt(Rational(0));
  Node one = nm->mkConstInt(Rational(1));
  Node two = nm->mkConstInt(Rational(2));
  Node three = nm->mkConstInt(Rational(3));
  Node negTwo = nm->mkConstInt(Rational(-2));
  Node threeHalves = nm->mkConstReal(Rational(3, 2));
  Node negFiveQuarters = nm->mkConstReal(Rational(-5, 4));

  // Two integer inequalities scaled by 1 and (- 5/4):
  //   (< (+ x y) 0) scaled by 1
  //   (>= y (- 2))  scaled by (- 5/4)
  Node p0 = nm->mkNode(Kind::LT, {nm->mkNode(Kind::ADD, {x, y}), zero});
  Node p1 = nm->mkNode(Kind::GEQ, {y, negTwo});
  std::shared_ptr<ProofNode> resPf =
      pnm->mkNode(ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                  {pnm->mkAssume(p0), pnm->mkAssume(p1)},
                  {one, negFiveQuarters});
  ASSERT_NE(resPf, nullptr);
  Node res = resPf->getResult();

  std::shared_ptr<ProofNode> pfStep =
      pnm->mkNode(ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                  {pnm->mkAssume(p0), pnm->mkAssume(p1)},
                  {one, negFiveQuarters});

  SubtypeElimNodeConverter nconv(nm);
  SubtypeElimConverterCallback cb(env);
  ASSERT_TRUE(cb.shouldConvert(pfStep));

  ProofNodeConverter converter(env, cb);
  std::shared_ptr<ProofNode> pfConv = converter.process(pfStep);
  ASSERT_NE(pfConv, nullptr);
  ASSERT_EQ(pfConv->getResult(), nconv.convert(res));

  // Ensure no SUBTYPE_ELIMINATION or MACRO_THEORY_REWRITE_RCONS_SIMPLE trust
  // steps were introduced, and the MACRO_ARITH_SCALE_SUM_UB step itself uses
  // well-sorted Real premises and Real scalar arguments.
  std::vector<std::shared_ptr<ProofNode>> steps;
  collectNodes(pfConv, steps);
  bool foundScaleSum = false;
  for (const std::shared_ptr<ProofNode>& step : steps)
  {
    if (step->getRule() == ProofRule::TRUST)
    {
      TrustId tid;
      ASSERT_TRUE(getTrustId(step->getArguments()[0], tid));
      ASSERT_NE(tid, TrustId::SUBTYPE_ELIMINATION);
      ASSERT_NE(tid, TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE);
    }
    if (step->getRule() == ProofRule::MACRO_ARITH_SCALE_SUM_UB)
    {
      foundScaleSum = true;
      for (const std::shared_ptr<ProofNode>& premPf : step->getChildren())
      {
        Node prem = premPf->getResult();
        ASSERT_TRUE(prem[0].getType().isReal());
        ASSERT_TRUE(prem[1].getType().isReal());
      }
      for (const Node& arg : step->getArguments())
      {
        ASSERT_TRUE(arg.getType().isReal());
      }
    }
  }
  ASSERT_TRUE(foundScaleSum);

  // Also verify mixed integral + non-integral scalars ((- 1) and 3/2) over Int
  // inequalities convert cleanly to Real without trust steps.
  Node q0 = nm->mkNode(
      Kind::LEQ,
      {nm->mkNode(Kind::ADD, {nm->mkNode(Kind::MULT, {two, x}),
                              nm->mkNode(Kind::MULT, {two, y})}),
       one});
  Node q1 = nm->mkNode(
      Kind::LEQ,
      {nm->mkNode(Kind::ADD, {nm->mkNode(Kind::MULT, {three, x}),
                              nm->mkNode(Kind::MULT, {two, y})}),
       two});
  std::shared_ptr<ProofNode> pfStep2 =
      pnm->mkNode(ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                  {pnm->mkAssume(q0), pnm->mkAssume(q1)},
                  {two, threeHalves});
  ASSERT_TRUE(cb.shouldConvert(pfStep2));

  std::shared_ptr<ProofNode> pfConv2 = converter.process(pfStep2);
  ASSERT_NE(pfConv2, nullptr);
  std::shared_ptr<ProofNode> resPf2 =
      pnm->mkNode(ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                  {pnm->mkAssume(q0), pnm->mkAssume(q1)},
                  {two, threeHalves});
  ASSERT_NE(resPf2, nullptr);
  ASSERT_EQ(pfConv2->getResult(), nconv.convert(resPf2->getResult()));
  steps.clear();
  collectNodes(pfConv2, steps);
  foundScaleSum = false;
  for (const std::shared_ptr<ProofNode>& step : steps)
  {
    if (step->getRule() == ProofRule::TRUST)
    {
      TrustId tid;
      ASSERT_TRUE(getTrustId(step->getArguments()[0], tid));
      ASSERT_EQ(tid, TrustId::ARITH_PRED_CAST_TYPE);
    }
    if (step->getRule() == ProofRule::MACRO_ARITH_SCALE_SUM_UB)
    {
      foundScaleSum = true;
      for (const std::shared_ptr<ProofNode>& premPf : step->getChildren())
      {
        Node prem = premPf->getResult();
        ASSERT_TRUE(prem[0].getType().isReal());
        ASSERT_TRUE(prem[1].getType().isReal());
      }
      for (const Node& arg : step->getArguments())
      {
        ASSERT_TRUE(arg.getType().isReal());
      }
    }
  }
  ASSERT_TRUE(foundScaleSum);
}

}  // namespace test
}  // namespace cvc5::internal
