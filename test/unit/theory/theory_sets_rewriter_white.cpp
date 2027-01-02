/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of sets rewriter
 */

#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/emptyset.h"
#include "test_smt.h"
#include "theory/datatypes/project_op.h"
#include "theory/datatypes/tuple_utils.h"
#include "theory/sets/normal_form.h"
#include "theory/sets/theory_sets_rewriter.h"
#include "util/rational.h"
#include "util/string.h"

namespace cvc5::internal {

using namespace theory;
using namespace theory::sets;

namespace test {

typedef expr::Attribute<Node, Node> attribute;

class TestTheoryWhiteSetsRewriter : public TestSmt
{
 protected:
  void SetUp() override
  {
    TestSmt::SetUp();
    d_rewriter.reset(new TheorySetsRewriter(d_nodeManager.get()));
  }
  std::unique_ptr<TheorySetsRewriter> d_rewriter;
};

TEST_F(TestTheoryWhiteSetsRewriter, map)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  Node one = d_nodeManager->mkConstInt(Rational(1));
  TypeNode stringType = d_nodeManager->stringType();
  TypeNode integerType = d_nodeManager->integerType();
  Node emptysetInteger =
      d_nodeManager->mkConst(EmptySet(d_nodeManager->mkSetType(integerType)));
  Node emptysetString =
      d_nodeManager->mkConst(EmptySet(d_nodeManager->mkSetType(stringType)));
  Node x = d_nodeManager->mkBoundVar("x", stringType);
  Node bound = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x);
  Node lambda = d_nodeManager->mkNode(Kind::LAMBDA, bound, one);

  // (set.map (lambda ((x U))  t) (as set.empty (Set String)) =
  // (as set.empty (Set Int))
  Node n1 = d_nodeManager->mkNode(Kind::SET_MAP, lambda, emptysetString);
  RewriteResponse response1 = d_rewriter->postRewrite(n1);
  ASSERT_TRUE(response1.d_node == emptysetInteger
              && response1.d_status == REWRITE_DONE);

  Node a = d_nodeManager->mkConst(String("a"));
  Node b = d_nodeManager->mkConst(String("b"));
  Node A = d_nodeManager->mkNode(Kind::SET_SINGLETON, a);
  Node B = d_nodeManager->mkNode(Kind::SET_SINGLETON, b);
  Node unionAB = d_nodeManager->mkNode(Kind::SET_UNION, A, B);

  // (set.map
  //   (lambda ((x String)) 1)
  //   (set.union (set.singleton "a") (set.singleton "b"))) = (set.singleton 1))
  Node n2 = d_nodeManager->mkNode(Kind::SET_MAP, lambda, unionAB);
  Node rewritten2 = rr->rewrite(n2);
  Node bag = d_nodeManager->mkNode(Kind::SET_SINGLETON, one);
  ASSERT_TRUE(rewritten2 == bag);

  //  - (set.map f (set.union K1 K2)) =
  //      (set.union (set.map f K1) (set.map f K2))
  Node k1 = d_skolemManager->mkDummySkolem("K1", A.getType());
  Node k2 = d_skolemManager->mkDummySkolem("K2", A.getType());
  Node f = d_skolemManager->mkDummySkolem("f", lambda.getType());
  Node unionK1K2 = d_nodeManager->mkNode(Kind::SET_UNION, k1, k2);
  Node n3 = d_nodeManager->mkNode(Kind::SET_MAP, f, unionK1K2);
  Node rewritten3 = rr->rewrite(n3);
  Node mapK1 = d_nodeManager->mkNode(Kind::SET_MAP, f, k1);
  Node mapK2 = d_nodeManager->mkNode(Kind::SET_MAP, f, k2);
  Node unionMapK1K2 = d_nodeManager->mkNode(Kind::SET_UNION, mapK1, mapK2);
  ASSERT_TRUE(rewritten3 == unionMapK1K2);
}

TEST_F(TestTheoryWhiteSetsRewriter, relationJoinAndTableJoin)
{
  Rewriter* rr = d_slvEngine->getEnv().getRewriter();
  TypeNode intType = d_nodeManager->integerType();
  TypeNode tup2Type = d_nodeManager->mkTupleType({intType, intType});
  TypeNode tup3Type =
      d_nodeManager->mkTupleType({intType, intType, intType});
  TypeNode tup4Type =
      d_nodeManager->mkTupleType({intType, intType, intType, intType});
  TypeNode tup6Type = d_nodeManager->mkTupleType(
      {intType, intType, intType, intType, intType, intType});

  auto mkInt = [&](int64_t v) {
    return d_nodeManager->mkConstInt(Rational(v));
  };
  auto mkTup = [&](TypeNode tn, const std::vector<int64_t>& vals) {
    std::vector<Node> elems;
    elems.reserve(vals.size());
    for (int64_t v : vals)
    {
      elems.push_back(mkInt(v));
    }
    return datatypes::TupleUtils::constructTupleFromElements(
        tn, elems, 0, elems.size() - 1);
  };
  auto mkRel = [&](TypeNode setType, const std::vector<Node>& tuples) {
    std::set<Node> elems(tuples.begin(), tuples.end());
    return sets::NormalForm::elementsToSet(elems, setType);
  };

  TypeNode rel2Type = d_nodeManager->mkSetType(tup2Type);
  TypeNode rel3Type = d_nodeManager->mkSetType(tup3Type);
  TypeNode rel4Type = d_nodeManager->mkSetType(tup4Type);
  TypeNode rel6Type = d_nodeManager->mkSetType(tup6Type);

  // Many-to-many RELATION_JOIN: {(1, 10), (2, 10), (3, 20)} join {(10, 100), (10, 200), (30, 300)}
  Node A = mkRel(rel2Type,
                 {mkTup(tup2Type, {1, 10}),
                  mkTup(tup2Type, {2, 10}),
                  mkTup(tup2Type, {3, 20})});
  Node B = mkRel(rel2Type,
                 {mkTup(tup2Type, {10, 100}),
                  mkTup(tup2Type, {10, 200}),
                  mkTup(tup2Type, {30, 300})});
  Node joined = rr->rewrite(d_nodeManager->mkNode(Kind::RELATION_JOIN, A, B));
  Node expectedRelJoin = mkRel(rel2Type,
                               {mkTup(tup2Type, {1, 100}),
                                mkTup(tup2Type, {1, 200}),
                                mkTup(tup2Type, {2, 100}),
                                mkTup(tup2Type, {2, 200})});
  ASSERT_EQ(joined, expectedRelJoin);

  // Disjoint RELATION_JOIN -> empty set
  Node BDisj = mkRel(rel2Type, {mkTup(tup2Type, {99, 100})});
  Node joinedEmpty =
      rr->rewrite(d_nodeManager->mkNode(Kind::RELATION_JOIN, A, BDisj));
  ASSERT_EQ(joinedEmpty, d_nodeManager->mkConst(EmptySet(rel2Type)));

  // Single-key RELATION_TABLE_JOIN: join col 1 of A with col 0 of B
  Node expectedTableJoin = mkRel(rel4Type,
                                 {mkTup(tup4Type, {1, 10, 10, 100}),
                                  mkTup(tup4Type, {1, 10, 10, 200}),
                                  mkTup(tup4Type, {2, 10, 10, 100}),
                                  mkTup(tup4Type, {2, 10, 10, 200})});
  Node op10 = d_nodeManager->mkConst(Kind::RELATION_TABLE_JOIN_OP,
                                     ProjectOp(std::vector<uint32_t>{1, 0}));
  Node tjoined =
      rr->rewrite(d_nodeManager->mkNode(Kind::RELATION_TABLE_JOIN, op10, A, B));
  ASSERT_EQ(tjoined, expectedTableJoin);

  // Multi-key RELATION_TABLE_JOIN on 3-column tables: cols (0, 1) <-> (0, 1)
  Node A3 = mkRel(rel3Type,
                  {mkTup(tup3Type, {1, 2, 10}),
                   mkTup(tup3Type, {1, 3, 20}),
                   mkTup(tup3Type, {2, 2, 30})});
  Node B3 = mkRel(rel3Type,
                  {mkTup(tup3Type, {1, 2, 100}),
                   mkTup(tup3Type, {1, 2, 200}),
                   mkTup(tup3Type, {2, 3, 300})});
  Node op0101 = d_nodeManager->mkConst(
      Kind::RELATION_TABLE_JOIN_OP,
      ProjectOp(std::vector<uint32_t>{0, 0, 1, 1}));
  Node tjoinedMulti = rr->rewrite(
      d_nodeManager->mkNode(Kind::RELATION_TABLE_JOIN, op0101, A3, B3));
  Node expectedMulti = mkRel(rel6Type,
                             {mkTup(tup6Type, {1, 2, 10, 1, 2, 100}),
                              mkTup(tup6Type, {1, 2, 10, 1, 2, 200})});
  ASSERT_EQ(tjoinedMulti, expectedMulti);

  // Zero-key Cartesian product RELATION_TABLE_JOIN
  Node A1 = mkRel(rel2Type, {mkTup(tup2Type, {1, 2})});
  Node B1 = mkRel(rel2Type, {mkTup(tup2Type, {3, 4}), mkTup(tup2Type, {5, 6})});
  Node opEmpty =
      d_nodeManager->mkConst(Kind::RELATION_TABLE_JOIN_OP, ProjectOp({}));
  Node tjoinedCart = rr->rewrite(
      d_nodeManager->mkNode(Kind::RELATION_TABLE_JOIN, opEmpty, A1, B1));
  Node expectedCart = mkRel(rel4Type,
                            {mkTup(tup4Type, {1, 2, 3, 4}),
                             mkTup(tup4Type, {1, 2, 5, 6})});
  ASSERT_EQ(tjoinedCart, expectedCart);

  // RELATION_JOIN_IMAGE: {(1, 10), (1, 20), (2, 30), (3, 40), (3, 50)} with min=2
  Node relImgIn = mkRel(rel2Type,
                        {mkTup(tup2Type, {1, 10}),
                         mkTup(tup2Type, {1, 20}),
                         mkTup(tup2Type, {2, 30}),
                         mkTup(tup2Type, {3, 40}),
                         mkTup(tup2Type, {3, 50})});
  TypeNode tup1Type = d_nodeManager->mkTupleType({intType});
  TypeNode rel1Type = d_nodeManager->mkSetType(tup1Type);
  Node joinImg = rr->rewrite(
      d_nodeManager->mkNode(Kind::RELATION_JOIN_IMAGE, relImgIn, mkInt(2)));
  Node expectedJoinImg =
      mkRel(rel1Type, {mkTup(tup1Type, {1}), mkTup(tup1Type, {3})});
  ASSERT_EQ(joinImg, expectedJoinImg);

  // Large 1,000-tuple disjoint and matching joins complete cleanly
  std::vector<Node> bigLeft;
  std::vector<Node> bigRightDisj;
  bigLeft.reserve(1000);
  bigRightDisj.reserve(1000);
  for (int64_t i = 0; i < 1000; ++i)
  {
    bigLeft.push_back(mkTup(tup2Type, {i, i}));
    bigRightDisj.push_back(mkTup(tup2Type, {i + 10000, i}));
  }
  Node nBigLeft = mkRel(rel2Type, bigLeft);
  Node nBigRightDisj = mkRel(rel2Type, bigRightDisj);
  ASSERT_EQ(
      rr->rewrite(d_nodeManager->mkNode(Kind::RELATION_JOIN, nBigLeft, nBigRightDisj)),
      d_nodeManager->mkConst(EmptySet(rel2Type)));
  ASSERT_EQ(
      rr->rewrite(d_nodeManager->mkNode(
          Kind::RELATION_TABLE_JOIN, op10, nBigLeft, nBigRightDisj)),
      d_nodeManager->mkConst(EmptySet(rel4Type)));
}

}  // namespace test
}  // namespace cvc5::internal
