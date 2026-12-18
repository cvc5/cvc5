/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Tests for traversal of shared Boolean formulas.
 */

#include "expr/node_algorithm.h"
#include "smt/smt_solver.h"
#include "test_smt.h"
#include "theory/difficulty_manager.h"
#include "theory/relevance_manager.h"
#include "util/rational.h"

namespace cvc5::internal::test {

using namespace theory;

class TestTheoryWhiteDifficulty : public TestSmt
{
};

TEST_F(TestTheoryWhiteDifficulty, sharedLemma)
{
  Env& env = d_slvEngine->getEnv();
  TheoryEngine* engine = d_slvEngine->d_smtSolver->getTheoryEngine();
  RelevanceManager rm(env, engine);
  DifficultyManager dm(env, &rm, Valuation(engine));
  TypeNode bt = d_nodeManager->booleanType();
  Node x = d_nodeManager->mkVar("x", bt);
  Node y = d_nodeManager->mkVar("y", bt);
  rm.d_rsetExp[x] = x;
  rm.d_rsetExp[y] = y;
  Node shared = d_nodeManager->mkNode(Kind::AND, x, y);
  Node nested = d_nodeManager->mkNode(Kind::OR, shared, x);
  // The shared conjunction occurs twice directly and once at greater depth.
  dm.notifyLemma(d_nodeManager->mkNode(Kind::OR, shared, shared, nested),
                 false);
  std::map<Node, Node> scores;
  dm.getDifficultyMap(scores, true);
  ASSERT_EQ(scores.size(), 2u);
  EXPECT_EQ(scores[x], d_nodeManager->mkConstInt(Rational(4)));
  EXPECT_EQ(scores[y], d_nodeManager->mkConstInt(Rational(3)));

  // A small DAG with too many occurrences to materialize individually.
  Node doubled = x;
  for (size_t i = 0; i < 40; ++i)
  {
    doubled = d_nodeManager->mkNode(Kind::OR, doubled, doubled);
  }
  dm.notifyLemma(d_nodeManager->mkNode(Kind::IMPLIES, doubled, y), true);
  dm.getDifficultyMap(scores, true);
  EXPECT_EQ(scores[x],
            d_nodeManager->mkConstInt(Rational((uint64_t{1} << 40) + 4)));
  EXPECT_EQ(scores[y], d_nodeManager->mkConstInt(Rational(4)));
}

TEST_F(TestTheoryWhiteDifficulty, sharedOperators)
{
  TypeNode bt = d_nodeManager->booleanType();
  Node x = d_nodeManager->mkVar("x", bt);
  Node n = x.negate();
  for (size_t i = 0; i < 8; ++i)
  {
    n = d_nodeManager->mkNode(Kind::AND, n, n);
  }
  std::map<TypeNode, std::unordered_set<Node>> ops;
  std::unordered_set<TNode> visited;
  expr::getOperatorsMap(n, ops, visited);
  EXPECT_EQ(visited.size(), 10u);
  ASSERT_EQ(ops.size(), 1u);
  EXPECT_EQ(ops[bt].size(), 2u);
  EXPECT_EQ(ops[bt].count(d_nodeManager->operatorOf(Kind::NOT)), 1u);
  EXPECT_EQ(ops[bt].count(d_nodeManager->operatorOf(Kind::AND)), 1u);
}

}  // namespace cvc5::internal::test
