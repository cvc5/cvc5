/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of CDProof and LazyCDProof across user-context push/pop
 * and incremental proof checking (issue #13335).
 */

#include <gtest/gtest.h>

#include "context/context.h"
#include "expr/skolem_manager.h"
#include "options/smt_options.h"
#include "proof/lazy_proof.h"
#include "proof/proof.h"
#include "proof/proof_node.h"
#include "smt/env.h"
#include "smt/solver_engine.h"
#include "test_api.h"
#include "test_env.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace test {

class TestProofBlackCdProof : public TestEnv
{
};

TEST_F(TestProofBlackCdProof, shadow_outer_level_assume)
{
  NodeManager nm;
  SkolemManager* sm = nm.getSkolemManager();
  Node x = sm->mkDummySkolem("x", nm.booleanType());
  Node y = sm->mkDummySkolem("y", nm.booleanType());
  Node z = sm->mkDummySkolem("z", nm.booleanType());
  Node conj1 = nm.mkNode(Kind::AND, {x, y});
  Node conj2 = nm.mkNode(Kind::AND, {z, y});
  Node notNotY = y.notNode().notNode();

  Options opts;
  opts.write_smt().produceProofs = true;
  SolverEngine slv(&nm, &opts);
  slv.finishInit();

  context::Context ctx;
  CDProof pf(slv.getEnv(), &ctx, "TestProofBlackCdProof", false);

  // Level 1: y is an assumption and notNotY = NOT_NOT_ELIM(y).
  pf.addStep(y, ProofRule::ASSUME, {}, {y});
  pf.addStep(notNotY, ProofRule::NOT_NOT_ELIM, {y}, {});
  std::shared_ptr<ProofNode> lvl1NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(lvl1NotNotY->getRule(), ProofRule::NOT_NOT_ELIM);
  ASSERT_EQ(lvl1NotNotY->getChildren()[0]->getRule(), ProofRule::ASSUME);

  // Level 2: shadow y with AND_ELIM(conj1, 1).
  ctx.push();
  pf.addStep(y, ProofRule::AND_ELIM, {conj1}, {nm.mkConstInt(Rational(1))});
  std::shared_ptr<ProofNode> lvl2NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(lvl2NotNotY->getRule(), ProofRule::NOT_NOT_ELIM);
  ASSERT_EQ(lvl2NotNotY->getChildren()[0]->getRule(), ProofRule::AND_ELIM);
  ASSERT_EQ(lvl2NotNotY->getChildren()[0]->getChildren()[0]->getResult(), conj1);
  // Level 1's ProofNode must not have been mutated in place.
  ASSERT_EQ(lvl1NotNotY->getChildren()[0]->getRule(), ProofRule::ASSUME);

  // Level 3: shadow conj1 (the ASSUME child of level 2's proof for y) with
  // AND_ELIM(conj2, 0), testing nested refresh propagation through parents.
  ctx.push();
  pf.addStep(
      conj1, ProofRule::AND_ELIM, {conj2}, {nm.mkConstInt(Rational(0))});
  std::shared_ptr<ProofNode> lvl3NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(lvl3NotNotY->getChildren()[0]->getRule(), ProofRule::AND_ELIM);
  ASSERT_EQ(lvl3NotNotY->getChildren()[0]->getChildren()[0]->getRule(),
            ProofRule::AND_ELIM);
  ASSERT_EQ(lvl3NotNotY->getChildren()[0]
                ->getChildren()[0]
                ->getChildren()[0]
                ->getResult(),
            conj2);
  ASSERT_EQ(lvl1NotNotY->getChildren()[0]->getRule(), ProofRule::ASSUME);
  ASSERT_EQ(lvl2NotNotY->getChildren()[0]->getChildren()[0]->getRule(),
            ProofRule::ASSUME);

  // Level 4: overwrite y directly with AND_ELIM(conj2, 1) (CDPOverwrite::ALWAYS).
  ctx.push();
  pf.addStep(y,
             ProofRule::AND_ELIM,
             {conj2},
             {nm.mkConstInt(Rational(1))},
             true,
             CDPOverwrite::ALWAYS);
  std::shared_ptr<ProofNode> lvl4NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(lvl4NotNotY->getChildren()[0]->getRule(), ProofRule::AND_ELIM);
  ASSERT_EQ(lvl4NotNotY->getChildren()[0]->getChildren()[0]->getResult(), conj2);
  ASSERT_EQ(lvl3NotNotY->getChildren()[0]->getChildren()[0]->getRule(),
            ProofRule::AND_ELIM);

  // Pop to level 3: must restore level 3's proof.
  ctx.pop();
  std::shared_ptr<ProofNode> pop3NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(pop3NotNotY->getChildren()[0]->getChildren()[0]->getRule(),
            ProofRule::AND_ELIM);

  // Pop to level 2: must restore level 2's proof (AND_ELIM(ASSUME(conj1), 1)).
  ctx.pop();
  std::shared_ptr<ProofNode> pop2NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(pop2NotNotY->getChildren()[0]->getRule(), ProofRule::AND_ELIM);
  ASSERT_EQ(pop2NotNotY->getChildren()[0]->getChildren()[0]->getRule(),
            ProofRule::ASSUME);
  ASSERT_EQ(pop2NotNotY->getChildren()[0]->getChildren()[0]->getResult(), conj1);

  // Pop to level 1: must restore level 1's untouched ASSUME(y).
  ctx.pop();
  std::shared_ptr<ProofNode> pop1NotNotY = pf.getProofFor(notNotY);
  ASSERT_EQ(pop1NotNotY->getChildren()[0]->getRule(), ProofRule::ASSUME);
  ASSERT_EQ(lvl1NotNotY->getChildren()[0]->getRule(), ProofRule::ASSUME);
}

TEST_F(TestProofBlackCdProof, lazy_outer_level_assume_with_late_generator)
{
  NodeManager nm;
  SkolemManager* sm = nm.getSkolemManager();
  Node x = sm->mkDummySkolem("x", nm.booleanType());
  Node notNotX = x.notNode().notNode();

  Options opts;
  opts.write_smt().produceProofs = true;
  SolverEngine slv(&nm, &opts);
  slv.finishInit();

  context::Context ctx;
  LazyCDProof pf(slv.getEnv(), nullptr, &ctx, "TestLazyCdProof", false);

  // Level 1: x has no generator yet; calling getProofFor caches notNotX and x
  // in d_allVisited.
  pf.addStep(notNotX, ProofRule::NOT_NOT_ELIM, {x}, {});
  std::shared_ptr<ProofNode> lvl1Pf = pf.getProofFor(notNotX);
  ASSERT_EQ(lvl1Pf->getChildren()[0]->getRule(), ProofRule::ASSUME);

  // Level 2: provide a lazy step for x via an external proof generator.
  ctx.push();
  Node p = sm->mkDummySkolem("p", nm.booleanType());
  Node conj = nm.mkNode(Kind::AND, {x, p});
  CDProof extGen(slv.getEnv(), &ctx, "ExtGen", false);
  extGen.addStep(x, ProofRule::AND_ELIM, {conj}, {nm.mkConstInt(Rational(0))});
  pf.addLazyStep(x, &extGen);
  std::shared_ptr<ProofNode> lvl2Pf = pf.getProofFor(notNotX);
  ASSERT_EQ(lvl2Pf->getChildren()[0]->getRule(), ProofRule::AND_ELIM);
  ASSERT_EQ(lvl2Pf->getChildren()[0]->getChildren()[0]->getResult(), conj);
  // Outer-level ASSUME must remain intact.
  ASSERT_EQ(lvl1Pf->getChildren()[0]->getRule(), ProofRule::ASSUME);

  // Pop to level 1: x must revert to ASSUME.
  ctx.pop();
  std::shared_ptr<ProofNode> pop1Pf = pf.getProofFor(notNotX);
  ASSERT_EQ(pop1Pf->getChildren()[0]->getRule(), ProofRule::ASSUME);
}

class TestApiBlackIssue13335 : public TestApi
{
};

TEST_F(TestApiBlackIssue13335, incremental_pop_shared_subclause_proofs)
{
  // Reproducer 1: --incremental --check-proofs --proof-check=eager
  {
    cvc5::Solver slv(d_tm);
    slv.setOption("incremental", "true");
    slv.setOption("check-proofs", "true");
    slv.setOption("proof-check", "eager");
    slv.setLogic("QF_LRA");

    Term s = d_tm.mkConst(d_real, "s");
    Term k = d_tm.mkConst(d_real, "k");
    Term zero = d_tm.mkReal(0);
    Term notDisj = d_tm.mkTerm(
        cvc5::Kind::NOT,
        {d_tm.mkTerm(cvc5::Kind::OR,
                     {d_tm.mkTerm(cvc5::Kind::LEQ, {s, zero}),
                      d_tm.mkTerm(cvc5::Kind::GT, {k, s})})});
    slv.assertFormula(d_tm.mkTerm(
        cvc5::Kind::AND, {d_tm.mkTerm(cvc5::Kind::GT, {zero, s}), notDisj}));
    slv.push();
    slv.assertFormula(d_tm.mkTerm(
        cvc5::Kind::OR,
        {d_tm.mkBoolean(false),
         d_tm.mkTerm(cvc5::Kind::AND,
                     {d_tm.mkTerm(cvc5::Kind::LT, {s, zero}), notDisj})}));
    ASSERT_TRUE(slv.checkSat().isUnsat());
    slv.pop();
    ASSERT_TRUE(slv.checkSat().isUnsat());
  }

  // Reproducer 2: stronger level-2 assertion with --incremental --check-proofs
  {
    cvc5::Solver slv(d_tm);
    slv.setOption("incremental", "true");
    slv.setOption("check-proofs", "true");
    slv.setLogic("QF_LRA");

    Term s = d_tm.mkConst(d_real, "s");
    Term k = d_tm.mkConst(d_real, "k");
    Term zero = d_tm.mkReal(0);
    Term five = d_tm.mkReal(5);
    Term notDisj = d_tm.mkTerm(
        cvc5::Kind::NOT,
        {d_tm.mkTerm(cvc5::Kind::OR,
                     {d_tm.mkTerm(cvc5::Kind::LEQ, {s, zero}),
                      d_tm.mkTerm(cvc5::Kind::GT, {k, s})})});
    slv.assertFormula(d_tm.mkTerm(
        cvc5::Kind::AND, {d_tm.mkTerm(cvc5::Kind::GT, {zero, s}), notDisj}));
    slv.push();
    slv.assertFormula(d_tm.mkTerm(
        cvc5::Kind::OR,
        {d_tm.mkBoolean(false),
         d_tm.mkTerm(cvc5::Kind::AND,
                     {d_tm.mkTerm(cvc5::Kind::GT, {k, five}),
                      d_tm.mkTerm(cvc5::Kind::LT, {s, zero}),
                      notDisj})}));
    ASSERT_TRUE(slv.checkSat().isUnsat());
    slv.pop();
    ASSERT_TRUE(slv.checkSat().isUnsat());
  }
}

}  // namespace test
}  // namespace cvc5::internal
