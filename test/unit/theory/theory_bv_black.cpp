/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for theory BV.
 */

#include <cmath>
#include <vector>

#include "context/context.h"
#include "expr/node.h"
#include "test_api.h"
#include "theory/bv/theory_bv_utils.h"
#include "theory/theory.h"
#include "theory/theory_engine.h"
#include "util/bitvector.h"

namespace cvc5::internal {

namespace test {

class TestTheoryBlackBv : public TestApi
{
 protected:
  void test_unsigned_overflow(cvc5::Kind kind, cvc5::Kind kindo)
  {
    d_solver->setOption("incremental", "true");
    for (uint32_t w = 1; w < 8; ++w)
    {
      d_solver->push();
      Term x = d_tm.mkConst(d_tm.mkBitVectorSort(w), "x");
      Term y = d_tm.mkConst(d_tm.mkBitVectorSort(w), "y");

      Op zext = d_tm.mkOp(cvc5::Kind::BITVECTOR_ZERO_EXTEND, {w});
      Term zx = d_tm.mkTerm(zext, {x});
      Term zy = d_tm.mkTerm(zext, {y});
      Term op = d_tm.mkTerm(kind, {zx, zy});
      Op ext = d_tm.mkOp(cvc5::Kind::BITVECTOR_EXTRACT, {2 * w - 1, w});
      Term lhs = d_tm.mkTerm(cvc5::Kind::DISTINCT,
                             {d_tm.mkTerm(ext, {op}), d_tm.mkBitVector(w)});
      Term rhs = d_tm.mkTerm(kindo, {x, y});
      Term eq = d_tm.mkTerm(cvc5::Kind::DISTINCT, {lhs, rhs});
      d_solver->assertFormula(eq);
      ASSERT_TRUE(d_solver->checkSat().isUnsat());
      d_solver->pop();
    }
  }

  void test_signed_overflow(cvc5::Kind kind, cvc5::Kind kindo)
  {
    d_solver->setOption("incremental", "true");
    d_solver->setOption("produce-models", "true");
    for (uint32_t w = 1; w < 8; ++w)
    {
      d_solver->push();
      Term x = d_tm.mkConst(d_tm.mkBitVectorSort(w), "x");
      Term y = d_tm.mkConst(d_tm.mkBitVectorSort(w), "y");

      Op sext = d_tm.mkOp(cvc5::Kind::BITVECTOR_SIGN_EXTEND, {w});
      Term zx = d_tm.mkTerm(sext, {x});
      Term zy = d_tm.mkTerm(sext, {y});
      Term op = d_tm.mkTerm(kind, {zx, zy});

      Term max =
          d_tm.mkBitVector(2 * w, static_cast<uint32_t>(std::pow(2, w - 1)));
      Term min = d_tm.mkTerm(cvc5::Kind::BITVECTOR_NEG, {max});

      Term lhs =
          d_tm.mkTerm(cvc5::Kind::OR,
                      {d_tm.mkTerm(cvc5::Kind::BITVECTOR_SLT, {op, min}),
                       d_tm.mkTerm(cvc5::Kind::BITVECTOR_SGE, {op, max})});
      if (kind == cvc5::Kind::BITVECTOR_SDIV)
      {
        lhs = d_tm.mkTerm(
            cvc5::Kind::AND,
            {d_tm.mkTerm(cvc5::Kind::DISTINCT, {y, d_tm.mkBitVector(w)}), lhs});
      }
      Term rhs = d_tm.mkTerm(kindo, {x, y});
      Term eq = d_tm.mkTerm(cvc5::Kind::DISTINCT, {lhs, rhs});
      d_solver->assertFormula(eq);
      ASSERT_TRUE(d_solver->checkSat().isUnsat());
      d_solver->pop();
    }
  }
};

TEST_F(TestTheoryBlackBv, nego)
{
  d_solver->setOption("incremental", "true");
  d_solver->setOption("produce-models", "true");
  for (uint32_t w = 1; w < 8; ++w)
  {
    d_solver->push();
    Term one = d_tm.mkBitVector(2 * w, 1);
    Term x = d_tm.mkConst(d_tm.mkBitVectorSort(w), "x");
    Term lhs = d_tm.mkTerm(
        cvc5::Kind::EQUAL,
        {x,
         d_tm.mkTerm(cvc5::Kind::BITVECTOR_SHL,
                     {d_tm.mkBitVector(w, 1), d_tm.mkBitVector(w, w - 1)})});
    Term rhs = d_tm.mkTerm(cvc5::Kind::BITVECTOR_NEGO, {x});
    ASSERT_TRUE(rhs.getKind() == cvc5::Kind::BITVECTOR_NEGO);
    Term eq = d_tm.mkTerm(cvc5::Kind::DISTINCT, {lhs, rhs});
    d_solver->assertFormula(eq);
    ASSERT_TRUE(d_solver->checkSat().isUnsat());
    d_solver->pop();
  }
}

TEST_F(TestTheoryBlackBv, uaddo)
{
  test_unsigned_overflow(cvc5::Kind::BITVECTOR_ADD,
                         cvc5::Kind::BITVECTOR_UADDO);
}

TEST_F(TestTheoryBlackBv, saddo)
{
  test_signed_overflow(cvc5::Kind::BITVECTOR_ADD, cvc5::Kind::BITVECTOR_SADDO);
}

TEST_F(TestTheoryBlackBv, umulo)
{
  test_unsigned_overflow(cvc5::Kind::BITVECTOR_MULT,
                         cvc5::Kind::BITVECTOR_UMULO);
}

TEST_F(TestTheoryBlackBv, smulo)
{
  test_signed_overflow(cvc5::Kind::BITVECTOR_MULT, cvc5::Kind::BITVECTOR_SMULO);
}

TEST_F(TestTheoryBlackBv, usubo)
{
  test_unsigned_overflow(cvc5::Kind::BITVECTOR_SUB,
                         cvc5::Kind::BITVECTOR_USUBO);
}

TEST_F(TestTheoryBlackBv, ssubo)
{
  test_signed_overflow(cvc5::Kind::BITVECTOR_SUB, cvc5::Kind::BITVECTOR_SSUBO);
}

TEST_F(TestTheoryBlackBv, sdivo)
{
  test_signed_overflow(cvc5::Kind::BITVECTOR_SDIV, cvc5::Kind::BITVECTOR_SDIVO);
}

TEST_F(TestTheoryBlackBv, reg8361)
{
  Solver slv(d_tm);
  slv.setLogic("QF_BV");

  Sort bvSort = d_tm.mkBitVectorSort(6);
  std::vector<Term> bvs;
  for (int i = 0; i < 64; i++)
  {
    bvs.push_back(d_tm.mkConst(bvSort));
  }

  slv.assertFormula(d_tm.mkTerm(cvc5::Kind::DISTINCT, bvs));
  ASSERT_TRUE(slv.checkSat().isSat());
  slv.resetAssertions();

  bvs.push_back(d_tm.mkConst(bvSort));
  slv.assertFormula(d_tm.mkTerm(cvc5::Kind::DISTINCT, bvs));
  ASSERT_TRUE(slv.checkSat().isUnsat());
}

TEST_F(TestTheoryBlackBv, bvite_non_bv_branches)
{
  Term c = d_tm.mkConst(d_tm.mkBitVectorSort(1), "c");
  Term tBool = d_tm.mkTrue();
  Term fBool = d_tm.mkFalse();
  Term bv4a = d_tm.mkBitVector(4, 1);
  Term bv4b = d_tm.mkBitVector(4, 2);
  Term bv8 = d_tm.mkBitVector(8, 1);

  // Non-bit-vector branches must be rejected instead of aborting.
  ASSERT_THROW(d_tm.mkTerm(cvc5::Kind::BITVECTOR_ITE, {c, tBool, fBool}),
               cvc5::CVC5ApiException);

  Sort setSort = d_tm.mkSetSort(d_tm.getIntegerSort());
  Term s1 = d_tm.mkEmptySet(setSort);
  Term s2 = d_tm.mkEmptySet(setSort);
  ASSERT_THROW(d_tm.mkTerm(cvc5::Kind::BITVECTOR_ITE, {c, s1, s2}),
               cvc5::CVC5ApiException);

  // Incomparable bit-vector branches are still rejected.
  ASSERT_THROW(d_tm.mkTerm(cvc5::Kind::BITVECTOR_ITE, {c, bv4a, bv8}),
               cvc5::CVC5ApiException);

  // Valid bit-vector branches succeed.
  Term valid = d_tm.mkTerm(cvc5::Kind::BITVECTOR_ITE, {c, bv4a, bv4b});
  ASSERT_EQ(valid.getSort(), d_tm.mkBitVectorSort(4));
}
}  // namespace test
}  // namespace cvc5::internal
