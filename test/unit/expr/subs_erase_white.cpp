/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of cvc5::internal::Subs.
 */

#include "test_node.h"
#include "expr/subs.h"

namespace cvc5::internal {
namespace test {

/* -------------------------------------------------------------------------- */

class TestSubsEraseWhite : public TestNode
{
 protected:
   Node d_x;

  void SetUp() override
  {
    TestNode::SetUp();
    d_x = d_skolemManager->mkDummySkolem("x", d_nodeManager->booleanType());
  }
};

TEST_F(TestSubsEraseWhite, erase)
{
  Subs sigma;
  sigma.add(d_x);
  ASSERT_TRUE(sigma.contains(d_x));
  sigma.erase(d_x);
  ASSERT_FALSE(sigma.contains(d_x));
}

}  // namespace test
}  // namespace cvc5::internal
