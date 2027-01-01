/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of sets theory utilities and reductions.
 */

#include "expr/skolem_manager.h"
#include "test_node.h"
#include "theory/sets/set_reduction.h"
#include "util/rational.h"

using namespace cvc5;

namespace cvc5::internal {
namespace test {

class TestTheoryWhiteSets : public TestNode
{
};

TEST_F(TestTheoryWhiteSets, reduce_fold_operator)
{
  TypeNode intType = d_nodeManager->integerType();
  TypeNode setType = d_nodeManager->mkSetType(intType);
  TypeNode funType = d_nodeManager->mkFunctionType({intType, intType}, intType);

  Node x = d_nodeManager->mkBoundVar("x", intType);
  Node acc = d_nodeManager->mkBoundVar("acc", intType);
  Node vl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, {x, acc});
  Node body = d_nodeManager->mkNode(Kind::ADD, {x, acc});
  Node f = d_nodeManager->mkNode(Kind::LAMBDA, {vl, body});
  Node zero = d_nodeManager->mkConstInt(Rational(0));
  Node A = d_nodeManager->mkVar("A", setType);
  Node fold = d_nodeManager->mkNode(Kind::SET_FOLD, {f, zero, A});

  std::vector<Node> asserts;
  Node ret = theory::sets::SetReduction::reduceFoldOperator(fold, asserts);
  ASSERT_EQ(ret.getType(), intType);
  ASSERT_EQ(asserts.size(), 5u);

  // The bounded quantified formula constrains indices 1 <= i <= n.
  ASSERT_EQ(asserts[0].getKind(), Kind::FORALL);
  Node qbody = asserts[0][1];
  ASSERT_EQ(qbody.getKind(), Kind::IMPLIES);
  ASSERT_EQ(qbody[1].getKind(), Kind::AND);

  bool hasNotMember = false;
  bool hasSubset = false;
  for (const Node& conj : qbody[1])
  {
    if (conj.getKind() == Kind::NOT && conj[0].getKind() == Kind::SET_MEMBER)
    {
      hasNotMember = true;
    }
    else if (conj.getKind() == Kind::SET_SUBSET && conj[1] == A)
    {
      hasSubset = true;
    }
  }
  ASSERT_TRUE(hasNotMember);
  ASSERT_TRUE(hasSubset);
}

}  // namespace test
}  // namespace cvc5::internal
