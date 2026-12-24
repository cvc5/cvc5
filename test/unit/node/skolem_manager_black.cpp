/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of cvc5::SkolemManager.
 */

#include <vector>

#include "expr/node_manager.h"
#include "expr/skolem_manager.h"
#include "test_node.h"

namespace cvc5::internal {
namespace test {

class TestNodeBlackSkolemManager : public TestNode
{
};

TEST_F(TestNodeBlackSkolemManager, mkPurifySkolem)
{
  Node x = d_skolemManager->mkDummySkolem("x", *d_intTypeNode);
  Node px = SkolemManager::mkPurifySkolem(x);
  ASSERT_EQ(px.getType(), x.getType());
  ASSERT_EQ(SkolemManager::getUnpurifiedForm(px), x);
  ASSERT_EQ(px, SkolemManager::mkPurifySkolem(x));
}

#ifdef CVC5_ASSERTIONS
TEST_F(TestNodeBlackSkolemManager, mkPurifySkolemSexpr)
{
  NodeManager* nm = d_nodeManager.get();
  Node x = d_skolemManager->mkDummySkolem("x", *d_intTypeNode);
  Node y = d_skolemManager->mkDummySkolem("y", *d_boolTypeNode);
  // symbolic expressions are never purified
  std::vector<Node> sexprs = {nm->mkNode(Kind::SEXPR, x),
                              nm->mkNode(Kind::SEXPR, y, x),
                              nm->mkNode(Kind::SEXPR, std::vector<Node>{})};
  for (const Node& s : sexprs)
  {
    ASSERT_DEATH(SkolemManager::mkPurifySkolem(s), "cannot purify");
    ASSERT_DEATH(d_skolemManager->mkSkolemFunction(SkolemId::PURIFY,
                                                   std::vector<Node>{s}),
                 "cannot purify");
  }
}
#endif /* CVC5_ASSERTIONS */

}  // namespace test
}  // namespace cvc5::internal
