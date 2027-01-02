/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of floating-point typing rules.
 */

#include "expr/node_manager.h"
#include "test_smt.h"
#include "util/floatingpoint.h"

namespace cvc5::internal {
namespace test {

class TestTheoryWhiteFpTypeRules : public TestSmt
{
};

TEST_F(TestTheoryWhiteFpTypeRules, to_bv_zero_width)
{
  Node rm = d_nodeManager->mkConst(RoundingMode::ROUND_NEAREST_TIES_TO_EVEN);
  FloatingPointSize fpSize(5, 11);
  Node x =
      d_nodeManager->mkVar("x", d_nodeManager->mkFloatingPointType(fpSize));
  Node def = d_nodeManager->mkConst(BitVector::mkZero(1));

  // Zero-width fp.to_ubv and fp.to_sbv must be rejected.
  Node opUbv0 = d_nodeManager->mkConst(FloatingPointToUBV(0));
  ASSERT_THROW(d_nodeManager->mkNode(opUbv0, {rm, x}).getType(true),
               TypeCheckingExceptionPrivate);

  Node opSbv0 = d_nodeManager->mkConst(FloatingPointToSBV(0));
  ASSERT_THROW(d_nodeManager->mkNode(opSbv0, {rm, x}).getType(true),
               TypeCheckingExceptionPrivate);

  Node opUbvTotal0 = d_nodeManager->mkConst(FloatingPointToUBVTotal(0));
  ASSERT_THROW(d_nodeManager->mkNode(opUbvTotal0, {rm, x, def}).getType(true),
               TypeCheckingExceptionPrivate);

  Node opSbvTotal0 = d_nodeManager->mkConst(FloatingPointToSBVTotal(0));
  ASSERT_THROW(d_nodeManager->mkNode(opSbvTotal0, {rm, x, def}).getType(true),
               TypeCheckingExceptionPrivate);

  // Positive widths are accepted.
  Node opUbv1 = d_nodeManager->mkConst(FloatingPointToUBV(1));
  ASSERT_EQ(d_nodeManager->mkNode(opUbv1, {rm, x}).getType(true),
            d_nodeManager->mkBitVectorType(1));

  Node opSbv1 = d_nodeManager->mkConst(FloatingPointToSBV(1));
  ASSERT_EQ(d_nodeManager->mkNode(opSbv1, {rm, x}).getType(true),
            d_nodeManager->mkBitVectorType(1));
}

TEST_F(TestTheoryWhiteFpTypeRules, to_bv_total_abstract_default)
{
  Node rm = d_nodeManager->mkConst(RoundingMode::ROUND_NEAREST_TIES_TO_EVEN);
  FloatingPointSize fpSize(5, 11);
  Node x =
      d_nodeManager->mkVar("x", d_nodeManager->mkFloatingPointType(fpSize));
  TypeNode absBv = d_nodeManager->mkAbstractType(Kind::BITVECTOR_TYPE);
  Node defAbs = d_nodeManager->mkVar("d", absBv);
  Node defWrong = d_nodeManager->mkConst(BitVector::mkZero(2));

  Node opUbvTotal4 = d_nodeManager->mkConst(FloatingPointToUBVTotal(4));
  ASSERT_EQ(d_nodeManager->mkNode(opUbvTotal4, {rm, x, defAbs}).getType(true),
            d_nodeManager->mkBitVectorType(4));
  ASSERT_THROW(
      d_nodeManager->mkNode(opUbvTotal4, {rm, x, defWrong}).getType(true),
      TypeCheckingExceptionPrivate);

  Node opSbvTotal4 = d_nodeManager->mkConst(FloatingPointToSBVTotal(4));
  ASSERT_EQ(d_nodeManager->mkNode(opSbvTotal4, {rm, x, defAbs}).getType(true),
            d_nodeManager->mkBitVectorType(4));
  ASSERT_THROW(
      d_nodeManager->mkNode(opSbvTotal4, {rm, x, defWrong}).getType(true),
      TypeCheckingExceptionPrivate);
}

TEST_F(TestTheoryWhiteFpTypeRules, component_abstract_fp)
{
  TypeNode absFp = d_nodeManager->mkAbstractType(Kind::FLOATINGPOINT_TYPE);
  TypeNode absAny = d_nodeManager->mkAbstractType(Kind::ABSTRACT_TYPE);
  TypeNode absBv = d_nodeManager->mkAbstractType(Kind::BITVECTOR_TYPE);
  Node xFp = d_nodeManager->mkVar("xfp", absFp);
  Node xAny = d_nodeManager->mkVar("xany", absAny);

  ASSERT_EQ(
      d_nodeManager->mkNode(Kind::FLOATINGPOINT_COMPONENT_EXPONENT, xFp)
          .getType(),
      absBv);
  ASSERT_EQ(
      d_nodeManager->mkNode(Kind::FLOATINGPOINT_COMPONENT_SIGNIFICAND, xFp)
          .getType(),
      absBv);
  ASSERT_EQ(
      d_nodeManager->mkNode(Kind::FLOATINGPOINT_COMPONENT_EXPONENT, xAny)
          .getType(),
      absBv);
  ASSERT_EQ(
      d_nodeManager->mkNode(Kind::FLOATINGPOINT_COMPONENT_SIGNIFICAND, xAny)
          .getType(),
      absBv);
}

}  // namespace test
}  // namespace cvc5::internal
