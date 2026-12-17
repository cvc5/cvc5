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

TEST_F(TestNodeBlackSkolemManager, mkPurifySkolemSexpr)
{
  NodeManager* nm = d_nodeManager.get();
  Node x = d_skolemManager->mkDummySkolem("x", *d_intTypeNode);
  Node y = d_skolemManager->mkDummySkolem("y", *d_boolTypeNode);
  Node px = SkolemManager::mkPurifySkolem(x);
  // a symbolic expression is purified as a single term, not as a list of
  // its children
  std::vector<Node> sexprs = {nm->mkNode(Kind::SEXPR, x),
                              nm->mkNode(Kind::SEXPR, y, x),
                              nm->mkNode(Kind::SEXPR, std::vector<Node>{})};
  std::vector<Node> skolems;
  for (const Node& s : sexprs)
  {
    Node k = SkolemManager::mkPurifySkolem(s);
    ASSERT_NE(k, px);
    ASSERT_EQ(k.getType(), s.getType());
    ASSERT_EQ(SkolemManager::getUnpurifiedForm(k), s);
    ASSERT_EQ(k.getSkolemId(), SkolemId::PURIFY);
    ASSERT_EQ(k,
              d_skolemManager->mkSkolemFunction(SkolemId::PURIFY,
                                                std::vector<Node>{s}));
    for (const Node& kprev : skolems)
    {
      ASSERT_NE(k, kprev);
    }
    skolems.push_back(k);
  }
}

}  // namespace test
}  // namespace cvc5::internal
