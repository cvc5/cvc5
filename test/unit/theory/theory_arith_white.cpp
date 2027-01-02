/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Whitebox tests for theory Arithmetic.
 */

#include <list>
#include <vector>

#include "context/context.h"
#include "expr/node.h"
#include "smt/smt_solver.h"
#include "test_smt.h"
#include "theory/arith/arith_msum.h"
#include "theory/arith/nl/piand_solver.h"
#include "theory/arith/theory_arith.h"
#include "theory/quantifiers_engine.h"
#include "theory/theory.h"
#include "theory/theory_engine.h"
#include "util/bitvector.h"
#include "util/rational.h"
#include "util/string.h"

namespace cvc5::internal {

using namespace theory;
using namespace theory::arith;
using namespace expr;
using namespace context;
using namespace smt;

namespace test {

class TestTheoryWhiteArith : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("incremental", "false");
    d_slvEngine->finishInit();
    TheoryEngine* te = d_slvEngine->d_smtSolver->getTheoryEngine();
    d_arith = static_cast<TheoryArith*>(te->d_theoryTable[THEORY_ARITH]);

    d_realType.reset(new TypeNode(d_nodeManager->realType()));
    d_intType.reset(new TypeNode(d_nodeManager->integerType()));
  }

  void fakeTheoryEnginePreprocess(TNode input)
  {
    Rewriter* rr = d_slvEngine->getEnv().getRewriter();
    Assert(input == rr->rewrite(input));
    TheoryEngine* te = d_slvEngine->d_smtSolver->getTheoryEngine();
    te->preRegister(input);
  }

  Theory::Effort d_level = Theory::EFFORT_FULL;
  TheoryArith* d_arith;
  std::unique_ptr<TypeNode> d_realType;
  std::unique_ptr<TypeNode> d_intType;
  const Rational d_zero = 0;
  const Rational d_one = 1;
};

TEST_F(TestTheoryWhiteArith, assert)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  Node x = d_nodeManager->mkVar(*d_realType);
  Node c = d_nodeManager->mkConstReal(d_zero);

  Node gt = d_nodeManager->mkNode(Kind::GT, x, c);
  Node leq = rr->rewrite(gt.notNode());
  fakeTheoryEnginePreprocess(leq);

  d_arith->assertFact(leq, true);

  d_arith->check(d_level);
}

TEST_F(TestTheoryWhiteArith, int_normal_form)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  Node x = d_nodeManager->mkVar(*d_intType);
  Node xr = d_nodeManager->mkVar(*d_realType);
  Node c0 = d_nodeManager->mkConstInt(d_zero);
  Node c1 = d_nodeManager->mkConstInt(d_one);
  Node c2 = d_nodeManager->mkConstInt(Rational(2));

  Node geq0 = d_nodeManager->mkNode(Kind::GEQ, x, c0);
  Node geq1 = d_nodeManager->mkNode(Kind::GEQ, x, c1);
  Node geq2 = d_nodeManager->mkNode(Kind::GEQ, x, c2);

  ASSERT_EQ(rr->rewrite(geq0), geq0);
  ASSERT_EQ(rr->rewrite(geq1), geq1);

  Node gt0 = d_nodeManager->mkNode(Kind::GT, x, c0);
  Node gt1 = d_nodeManager->mkNode(Kind::GT, x, c1);

  ASSERT_EQ(rr->rewrite(gt0), rr->rewrite(geq1));
  ASSERT_EQ(rr->rewrite(gt1), rr->rewrite(geq2));

  Node lt0 = d_nodeManager->mkNode(Kind::LT, x, c0);
  Node lt1 = d_nodeManager->mkNode(Kind::LT, x, c1);

  ASSERT_EQ(rr->rewrite(lt0), rr->rewrite(geq0.notNode()));
  ASSERT_EQ(rr->rewrite(lt1), rr->rewrite(geq1.notNode()));

  Node leq0 = d_nodeManager->mkNode(Kind::LEQ, x, c0);
  Node leq1 = d_nodeManager->mkNode(Kind::LEQ, x, c1);

  ASSERT_EQ(rr->rewrite(leq0), rr->rewrite(geq1.notNode()));
  ASSERT_EQ(rr->rewrite(leq1), rr->rewrite(geq2.notNode()));

  // (abs x) --> (abs x)
  Node absX = d_nodeManager->mkNode(Kind::ABS, x);
  ASSERT_EQ(rr->rewrite(absX), absX);

  // (exp (+ 2 + x)) --> (* (exp x) (exp 1) (exp 1))
  Node cr0 = d_nodeManager->mkConstReal(d_zero);
  Node t =
      d_nodeManager
          ->mkNode(Kind::EXPONENTIAL, d_nodeManager->mkNode(Kind::ADD, c2, xr))
          .eqNode(cr0);
  ASSERT_EQ(rr->rewrite(rr->rewrite(t)), rr->rewrite(t));
}

TEST_F(TestTheoryWhiteArith, msum_isolate_mixed)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  Node x = d_nodeManager->mkVar(*d_intType);
  Node y = d_nodeManager->mkVar(*d_intType);
  Node r = d_nodeManager->mkVar(*d_realType);

  // the monomial sum x - r, where x is an integer and r is a real
  std::map<Node, Node> msum;
  msum[x] = Node::null();
  msum[r] = d_nodeManager->mkConstReal(Rational(-1));

  // No equality for x is equivalent to (x - r = 0). In particular,
  // (= x (to_int r)) is weaker, hence we fail.
  Node veq;
  ASSERT_EQ(ArithMSum::isolate(x, msum, veq, Kind::EQUAL), 0);
  ASSERT_EQ(ArithMSum::isolate(x, msum, veq, Kind::EQUAL, true), 0);

  // The exact solution for x is still available.
  Node veqc, val;
  ASSERT_EQ(ArithMSum::isolate(x, msum, veqc, val, Kind::EQUAL), 1);
  ASSERT_TRUE(veqc.isNull());
  ASSERT_EQ(rr->rewrite(val), r);

  // Inequalities between integer and real terms are exact.
  veq = Node::null();
  ASSERT_EQ(ArithMSum::isolate(x, msum, veq, Kind::GEQ), 1);
  ASSERT_EQ(veq.getKind(), Kind::GEQ);
  ASSERT_EQ(veq[0], x);
  ASSERT_EQ(rr->rewrite(veq[1]), r);

  // We can solve for the real r.
  veq = Node::null();
  ASSERT_EQ(ArithMSum::isolate(r, msum, veq, Kind::EQUAL), 1);
  ASSERT_EQ(veq.getKind(), Kind::EQUAL);
  ASSERT_EQ(veq[0], r);
  ASSERT_EQ(rr->rewrite(veq[1]),
            rr->rewrite(d_nodeManager->mkNode(Kind::TO_REAL, x)));

  // We can solve for x in the integer sum x - y.
  std::map<Node, Node> msumi;
  msumi[x] = Node::null();
  msumi[y] = d_nodeManager->mkConstInt(Rational(-1));
  veq = Node::null();
  ASSERT_EQ(ArithMSum::isolate(x, msumi, veq, Kind::EQUAL), 1);
  ASSERT_EQ(veq.getKind(), Kind::EQUAL);
  ASSERT_EQ(veq[0], x);
  ASSERT_EQ(rr->rewrite(veq[1]), y);
}

TEST_F(TestTheoryWhiteArith, pow_type_rule)
{
  Node tBool = d_nodeManager->mkConst(true);
  Node bv = d_nodeManager->mkConst(BitVector::mkOne(4));
  Node str = d_nodeManager->mkConst(String("a"));
  Node i0 = d_nodeManager->mkConstInt(Rational(2));
  Node i1 = d_nodeManager->mkConstInt(Rational(3));
  Node r0 = d_nodeManager->mkConstReal(Rational(2));
  Node r1 = d_nodeManager->mkConstReal(Rational(3));
  TypeNode absType = d_nodeManager->mkAbstractType(Kind::ABSTRACT_TYPE);
  Node absVar = d_nodeManager->mkVar("a", absType);

  // Non-arithmetic operands must be rejected.
  ASSERT_THROW(d_nodeManager->mkNode(Kind::POW, tBool, tBool).getType(true),
               TypeCheckingExceptionPrivate);
  ASSERT_THROW(d_nodeManager->mkNode(Kind::POW, bv, bv).getType(true),
               TypeCheckingExceptionPrivate);
  ASSERT_THROW(d_nodeManager->mkNode(Kind::POW, str, str).getType(true),
               TypeCheckingExceptionPrivate);
  ASSERT_THROW(d_nodeManager->mkNode(Kind::POW, i0, tBool).getType(true),
               TypeCheckingExceptionPrivate);

  // Valid arithmetic and abstract operands are accepted.
  ASSERT_EQ(d_nodeManager->mkNode(Kind::POW, i0, i1).getType(true),
            *d_intType);
  ASSERT_EQ(d_nodeManager->mkNode(Kind::POW, r0, r1).getType(true),
            *d_realType);
  ASSERT_EQ(d_nodeManager->mkNode(Kind::POW, i0, absVar).getType(true),
            *d_intType);
  ASSERT_EQ(d_nodeManager->mkNode(Kind::POW, absVar, absVar).getType(true),
            absType);
}
}  // namespace test
}  // namespace cvc5::internal
