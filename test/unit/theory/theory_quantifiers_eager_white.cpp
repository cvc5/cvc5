/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for the utilities of the eager E-matching core.
 */

#include <memory>
#include <vector>

#include "expr/node.h"
#include "expr/node_algorithm.h"
#include "proof/eager_proof_generator.h"
#include "proof/proof_node.h"
#include "proof/trust_id.h"
#include "proof/trust_node.h"
#include "smt/env.h"
#include "test_smt.h"
#include "theory/quantifiers/eager/lemma_proof_generator.h"
#include "theory/quantifiers/eager/quantifier_normalizer.h"
#include "util/rational.h"

namespace cvc5::internal {

using namespace theory::quantifiers::eager;

namespace test {

class TestTheoryWhiteQuantifiersEager : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();

    d_int = d_nodeManager->integerType();
    d_bool = d_nodeManager->booleanType();
    d_false = d_nodeManager->mkConst(false);
    d_zero = d_nodeManager->mkConstInt(Rational(0));
    d_a = d_nodeManager->mkVar("a", d_bool);
    d_b = d_nodeManager->mkVar("b", d_bool);
    d_d = d_nodeManager->mkVar("d", d_bool);
    d_p =
        d_nodeManager->mkVar("P", d_nodeManager->mkFunctionType(d_int, d_bool));
    d_f = d_nodeManager->mkVar(
        "f", d_nodeManager->mkFunctionType({d_int, d_int}, d_int));
  }

  /** The closure of kind k with the single variable v and the given body. */
  Node mkClosure(Kind k, const Node& v, const Node& body)
  {
    return d_nodeManager->mkNode(
        k, d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, v), body);
  }

  /** Check that pg gives a closed proof of f. */
  void checkProof(LemmaProofGenerator& pg, const Node& f)
  {
    ASSERT_TRUE(pg.hasProofFor(f));
    std::shared_ptr<ProofNode> pf = pg.getProofFor(f);
    ASSERT_NE(pf, nullptr);
    ASSERT_EQ(pf->getResult(), f);
    ASSERT_TRUE(pf->isClosed());
  }

  /**
   * Check the proof of the lemma form weakened by the negation of d, where
   * form is its own preprocessed form.
   */
  void checkWeakened(const Node& form, const Node& d)
  {
    Env& env = d_slvEngine->getEnv();
    EagerProofGenerator epg(env);
    LemmaProofGenerator pg(env);
    TrustNode trn = epg.mkTrustNodeTrusted(form, TrustId::THEORY_LEMMA, {}, {});
    pg.notifyPreprocessed(form, form, trn, TrustNode::null());
    Node w = pg.mkWeakened(form, d);
    ASSERT_FALSE(w.isNull());
    checkProof(pg, w);
  }

  TypeNode d_int;
  TypeNode d_bool;
  Node d_false;
  Node d_zero;
  Node d_a;
  Node d_b;
  Node d_d;
  Node d_p;
  Node d_f;
};

TEST_F(TestTheoryWhiteQuantifiersEager, instance_proof)
{
  LemmaProofGenerator pg(d_slvEngine->getEnv());
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node px = d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x);
  Node q = mkClosure(Kind::FORALL, x, px);
  Node lem = pg.mkInstance(q, {d_zero});
  ASSERT_EQ(lem,
            d_nodeManager->mkNode(
                Kind::IMPLIES,
                q,
                d_nodeManager->mkNode(Kind::APPLY_UF, d_p, d_zero)));
  checkProof(pg, lem);
}

TEST_F(TestTheoryWhiteQuantifiersEager, instance_proof_false_body)
{
  // SCOPE concludes (not q) instead of (=> q false)
  LemmaProofGenerator pg(d_slvEngine->getEnv());
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q = mkClosure(Kind::FORALL, x, d_false);
  Node lem = pg.mkInstance(q, {d_zero});
  ASSERT_EQ(lem, d_nodeManager->mkNode(Kind::IMPLIES, q, d_false));
  checkProof(pg, lem);
}

TEST_F(TestTheoryWhiteQuantifiersEager, instance_user_context)
{
  Env& env = d_slvEngine->getEnv();
  LemmaProofGenerator pg(env);
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x));
  env.getUserContext()->push();
  Node lem = pg.mkInstance(q, {d_zero});
  checkProof(pg, lem);
  // the instance is dropped with its user scope, and can be made again
  env.getUserContext()->pop();
  ASSERT_FALSE(pg.hasProofFor(lem));
  ASSERT_EQ(lem, pg.mkInstance(q, {d_zero}));
  checkProof(pg, lem);
}

TEST_F(TestTheoryWhiteQuantifiersEager, weakened_proof)
{
  Node ab = d_nodeManager->mkNode(Kind::OR, d_a, d_b);
  for (const Node& d : {d_d, d_d.notNode()})
  {
    checkWeakened(d_a, d);
    checkWeakened(ab, d);
  }
}

TEST_F(TestTheoryWhiteQuantifiersEager, weakened_proof_false)
{
  // SCOPE concludes (not d) instead of (=> d false)
  for (const Node& d : {d_d, d_d.notNode()})
  {
    checkWeakened(d_false, d);
  }
}

TEST_F(TestTheoryWhiteQuantifiersEager, weakened_proof_no_generator)
{
  // neither the lemma nor its preprocessing has a proof generator
  LemmaProofGenerator pg(d_slvEngine->getEnv());
  pg.notifyPreprocessed(
      d_a, d_a, TrustNode::mkTrustLemma(d_a), TrustNode::null());
  checkProof(pg, pg.mkWeakened(d_a, d_d));
  Node ab = d_nodeManager->mkNode(Kind::AND, d_a, d_b);
  pg.notifyPreprocessed(d_b,
                        d_b,
                        TrustNode::mkTrustLemma(ab),
                        TrustNode::mkTrustRewrite(ab, d_b));
  checkProof(pg, pg.mkWeakened(d_b, d_d));
}

TEST_F(TestTheoryWhiteQuantifiersEager, normalize_alpha_equivalent)
{
  QuantifierNormalizer qn(d_nodeManager.get());
  std::vector<Node> qs;
  for (const char* name : {"y", "z"})
  {
    Node x = d_nodeManager->mkBoundVar("x", d_int);
    Node v = d_nodeManager->mkBoundVar(name, d_int);
    Node fvx = d_nodeManager->mkNode(Kind::APPLY_UF, d_f, v, x);
    Node body = d_nodeManager->mkNode(Kind::APPLY_UF, d_p, fvx);
    qs.push_back(mkClosure(Kind::FORALL, x, mkClosure(Kind::EXISTS, v, body)));
  }
  ASSERT_NE(qs[0], qs[1]);
  Node n = qn.normalize(qs[0]);
  ASSERT_EQ(n, qn.normalize(qs[1]));
  ASSERT_EQ(n, qn.normalize(n));
  ASSERT_FALSE(expr::hasFreeVar(n));
}

TEST_F(TestTheoryWhiteQuantifiersEager, normalize_operator)
{
  // the bound variable g is an operator
  QuantifierNormalizer qn(d_nodeManager.get());
  TypeNode ii = d_nodeManager->mkFunctionType(d_int, d_int);
  Node g = d_nodeManager->mkBoundVar("g", ii);
  Node g0 = d_nodeManager->mkNode(Kind::APPLY_UF, g, d_zero);
  Node q = mkClosure(
      Kind::FORALL, g, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, g0));
  Node ev = qn.mkVar(0, ii);
  Node ev0 = d_nodeManager->mkNode(Kind::APPLY_UF, ev, d_zero);
  Node expected = mkClosure(
      Kind::FORALL, ev, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, ev0));
  ASSERT_EQ(expected, qn.normalize(q));
  ASSERT_FALSE(expr::hasFreeVar(qn.normalize(q)));
}

TEST_F(TestTheoryWhiteQuantifiersEager, normalize_other_binder)
{
  // the variables of binders other than quantifiers keep their names, while
  // those of the enclosing quantifiers are renamed under them
  QuantifierNormalizer qn(d_nodeManager.get());
  Node p = d_nodeManager->mkVar(
      "Q",
      d_nodeManager->mkFunctionType(d_nodeManager->mkFunctionType(d_int, d_int),
                                    d_bool));
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node y = d_nodeManager->mkBoundVar("y", d_int);
  Node ev = qn.mkVar(0, d_int);
  Node lam = mkClosure(
      Kind::LAMBDA, y, d_nodeManager->mkNode(Kind::APPLY_UF, d_f, y, x));
  Node lamEv = mkClosure(
      Kind::LAMBDA, y, d_nodeManager->mkNode(Kind::APPLY_UF, d_f, y, ev));
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, p, lam));
  Node expected = mkClosure(
      Kind::FORALL, ev, d_nodeManager->mkNode(Kind::APPLY_UF, p, lamEv));
  ASSERT_EQ(expected, qn.normalize(q));
}

}  // namespace test
}  // namespace cvc5::internal
