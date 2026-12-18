/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of the datatypes rewriter.
 */

#include <vector>

#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "test_smt.h"
#include "theory/datatypes/theory_datatypes_utils.h"
#include "util/rational.h"

namespace cvc5::internal {

using namespace theory;
using namespace theory::datatypes;

namespace test {

class TestTheoryWhiteDatatypesRewriter : public TestSmt
{
};

/**
 * The constructor of a parametric datatype may be applied with or without a
 * type ascription. The two forms are the same constructor, hence they must
 * never clash.
 */
TEST_F(TestTheoryWhiteDatatypesRewriter, consEqAscription)
{
  NodeManager* nm = d_nodeManager.get();
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  // (P X) = nil | cons(hd : X, tl : (P X))
  TypeNode x = nm->mkSort("X");
  DType p("P", {x});
  std::shared_ptr<DTypeConstructor> nil =
      std::make_shared<DTypeConstructor>("nil");
  p.addConstructor(nil);
  std::shared_ptr<DTypeConstructor> cons =
      std::make_shared<DTypeConstructor>("cons");
  cons->addArg("hd", x);
  cons->addArgSelf("tl");
  p.addConstructor(cons);
  TypeNode pt = nm->mkDatatypeType(p);
  const DType& dt = pt.getDType();
  TypeNode intt = nm->integerType();
  TypeNode pint = dt.getTypeNode({intt});

  Node i = d_skolemManager->mkDummySkolem("i", intt);
  Node j = d_skolemManager->mkDummySkolem("j", intt);
  Node d = d_skolemManager->mkDummySkolem("d", pint);
  Node zero = nm->mkConstInt(Rational(0));
  Node one = nm->mkConstInt(Rational(1));
  Node truen = nm->mkConst(true);
  Node falsen = nm->mkConst(false);
  // the bare and the ascribed constructor
  Node consB = dt[1].getConstructor();
  Node consA = dt[1].getInstantiatedConstructor(pint);
  ASSERT_NE(consB, consA);
  Node nilA = nm->mkNode(Kind::APPLY_CONSTRUCTOR,
                         dt[0].getInstantiatedConstructor(pint));

  Node consBid = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consB, i, d);
  Node consAid = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consA, i, d);
  Node consBjd = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consB, j, d);
  Node consB0d = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consB, zero, d);
  Node consA1d = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consA, one, d);
  ASSERT_EQ(consBid.getType(), pint);
  ASSERT_EQ(consAid.getType(), pint);

  for (bool swap : {false, true})
  {
    // (= (cons i d) ((as cons (P Int)) i d)) is true
    Node eq = swap ? consAid.eqNode(consBid) : consBid.eqNode(consAid);
    std::vector<Node> rew;
    ASSERT_FALSE(utils::checkClash(eq[0], eq[1], rew));
    ASSERT_TRUE(rew.empty());
    ASSERT_TRUE(
        rr->rewriteViaRule(ProofRewriteRule::MACRO_DT_CONS_EQ, eq).isNull());
    ASSERT_TRUE(
        rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ_CLASH, eq).isNull());
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ, eq),
              nm->mkNode(Kind::AND, i.eqNode(i), d.eqNode(d)));
    ASSERT_EQ(rr->rewrite(eq), truen);

    // (= (cons j d) ((as cons (P Int)) i d)) is (= j i)
    eq = swap ? consAid.eqNode(consBjd) : consBjd.eqNode(consAid);
    Node eqArg = eq[0][0].eqNode(eq[1][0]);
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::MACRO_DT_CONS_EQ, eq),
              eqArg);
    ASSERT_TRUE(
        rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ_CLASH, eq).isNull());
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ, eq),
              nm->mkNode(Kind::AND, eqArg, d.eqNode(d)));

    // (= (cons 0 d) ((as cons (P Int)) 1 d)) is false, since 0 and 1 are
    // distinct values
    eq = swap ? consA1d.eqNode(consB0d) : consB0d.eqNode(consA1d);
    std::vector<size_t> path;
    ASSERT_TRUE(utils::checkClash(eq[0], eq[1], rew, true, path));
    ASSERT_EQ(path, std::vector<size_t>{0});
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::MACRO_DT_CONS_EQ, eq),
              falsen);
    ASSERT_TRUE(
        rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ_CLASH, eq).isNull());

    // (= (cons i d) (as nil (P Int))) is false, since the constructors differ
    eq = swap ? nilA.eqNode(consBid) : consBid.eqNode(nilA);
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::MACRO_DT_CONS_EQ, eq),
              falsen);
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ_CLASH, eq),
              falsen);
    ASSERT_TRUE(rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ, eq).isNull());

    // (= (cons i (cons j d)) ((as cons (P Int)) i (as nil (P Int)))) is false,
    // since the constructors differ in the second argument
    Node consBiBjd = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consB, i, consBjd);
    Node consAinil = nm->mkNode(Kind::APPLY_CONSTRUCTOR, consA, i, nilA);
    eq = swap ? consAinil.eqNode(consBiBjd) : consBiBjd.eqNode(consAinil);
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::MACRO_DT_CONS_EQ, eq),
              falsen);
    ASSERT_EQ(rr->rewriteViaRule(ProofRewriteRule::DT_CONS_EQ_CLASH, eq),
              falsen);
  }
}

}  // namespace test
}  // namespace cvc5::internal
