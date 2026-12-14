/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of node_algorithm.{h,cpp}
 */

#include <string>
#include <vector>

#include "base/output.h"
#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node_algorithm.h"
#include "expr/node_manager.h"
#include "test_node.h"
#include "theory/bv/theory_bv_utils.h"
#include "util/bitvector.h"
#include "util/integer.h"
#include "util/rational.h"

namespace cvc5::internal {

using namespace expr;

namespace test {

class TestNodeBlackNodeAlgorithm : public TestNode
{
 protected:
  void checkFreeVariables(Node n, const std::unordered_set<Node>& expected)
  {
    std::unordered_set<Node> fvs;
    EXPECT_EQ(getFreeVariables(n, fvs), !expected.empty());
    EXPECT_EQ(fvs, expected);
    EXPECT_EQ(hasFreeVar(n), !expected.empty());
    bool wasShadow = false;
    EXPECT_EQ(hasFreeOrShadowedVar(n, wasShadow), !expected.empty());
    EXPECT_FALSE(wasShadow);
  }
};

TEST_F(TestNodeBlackNodeAlgorithm, get_free_variables_set_comprehension)
{
  Node x = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node y = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node z = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node bvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x);
  Node closed =
      d_nodeManager->mkNode(Kind::SET_COMPREHENSION, bvl, x.eqNode(x), x);
  Node value = d_nodeManager->mkNode(Kind::ADD, x, y);
  Node open =
      d_nodeManager->mkNode(Kind::SET_COMPREHENSION, bvl, x.eqNode(x), value);
  Node both =
      d_nodeManager->mkNode(Kind::SET_COMPREHENSION, bvl, x.eqNode(z), value);

  ASSERT_TRUE(open.getType(true).isSet());
  checkFreeVariables(closed, {});
  // y occurs only in the element expression, not the predicate.
  checkFreeVariables(open, {y});
  checkFreeVariables(both, {y, z});

  // An enclosing binder also binds occurrences in the element expression.
  Node outerBvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, y);
  checkFreeVariables(d_nodeManager->mkNode(Kind::LAMBDA, outerBvl, open), {});
  std::unordered_set<TNode> scope{y};
  std::unordered_set<Node> fvs;
  EXPECT_FALSE(getFreeVariablesScope(open, fvs, scope));
  EXPECT_TRUE(fvs.empty());
  EXPECT_FALSE(hasFreeVariablesScope(open, scope));
  EXPECT_EQ(scope, std::unordered_set<TNode>{y});
}

TEST_F(TestNodeBlackNodeAlgorithm, get_free_variables_match)
{
  TypeNode tupleType = d_nodeManager->mkTupleType({*d_intTypeNode});
  Node tuple = d_skolemManager->mkDummySkolem("t", tupleType);
  Node x = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node y = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node bvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x);
  Node pattern = d_nodeManager->mkNode(
      Kind::APPLY_CONSTRUCTOR, tupleType.getDType()[0].getConstructor(), x);
  Node closedCase =
      d_nodeManager->mkNode(Kind::MATCH_BIND_CASE, bvl, pattern, x);
  Node openCase = d_nodeManager->mkNode(Kind::MATCH_BIND_CASE,
                                        bvl,
                                        pattern,
                                        d_nodeManager->mkNode(Kind::ADD, x, y));
  Node closed = d_nodeManager->mkNode(Kind::MATCH, tuple, closedCase);
  Node open = d_nodeManager->mkNode(Kind::MATCH, tuple, openCase);

  ASSERT_EQ(open.getType(true), *d_intTypeNode);
  checkFreeVariables(closed, {});
  // y occurs only in the branch result, not the pattern.
  checkFreeVariables(open, {y});

  Node outerBvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, y);
  checkFreeVariables(d_nodeManager->mkNode(Kind::LAMBDA, outerBvl, open), {});
  // The case's binding of x must not extend outside the match.
  checkFreeVariables(d_nodeManager->mkNode(Kind::ADD, closed, x), {x});
}

TEST_F(TestNodeBlackNodeAlgorithm, get_free_variables_annotations)
{
  Node x = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node y = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node bvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x);
  Node outerBvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, y);
  Node body = x.eqNode(x);
  Node value = d_nodeManager->mkNode(Kind::ADD, x, y);
  for (Kind qk : {Kind::FORALL, Kind::EXISTS})
  {
    for (Kind ak : {Kind::INST_PATTERN, Kind::INST_NO_PATTERN, Kind::INST_POOL})
    {
      SCOPED_TRACE(qk);
      SCOPED_TRACE(ak);
      Node boundTerm = x;
      Node freeTerm = value;
      if (ak == Kind::INST_POOL)
      {
        boundTerm = d_nodeManager->mkNode(Kind::SET_SINGLETON, boundTerm);
        freeTerm = d_nodeManager->mkNode(Kind::SET_SINGLETON, freeTerm);
      }
      Node closedAnn = d_nodeManager->mkNode(
          Kind::INST_PATTERN_LIST, d_nodeManager->mkNode(ak, boundTerm));
      Node openAnn = d_nodeManager->mkNode(Kind::INST_PATTERN_LIST,
                                           d_nodeManager->mkNode(ak, freeTerm));
      Node closed = d_nodeManager->mkNode(qk, bvl, body, closedAnn);
      Node open = d_nodeManager->mkNode(qk, bvl, body, openAnn);

      ASSERT_TRUE(open.getType(true).isBoolean());
      checkFreeVariables(closed, {});
      // y occurs only in the annotation.
      checkFreeVariables(open, {y});
      checkFreeVariables(d_nodeManager->mkNode(Kind::FORALL, outerBvl, open),
                         {});
    }
  }
}

TEST_F(TestNodeBlackNodeAlgorithm, get_free_variables_pools)
{
  Node x = d_nodeManager->mkBoundVar(*d_intTypeNode);
  Node y = d_nodeManager->mkBoundVar(*d_intTypeNode);
  // Pools declared by declare-pool are variables that are not bound by any
  // binder. They are not free variables of the annotations using them.
  Node pool =
      d_nodeManager->mkBoundVar(d_nodeManager->mkSetType(*d_intTypeNode));
  Node bvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x);
  Node body = x.eqNode(x);
  Node value = d_nodeManager->mkNode(Kind::ADD, x, y);
  for (Kind ak :
       {Kind::INST_POOL, Kind::INST_ADD_TO_POOL, Kind::SKOLEM_ADD_TO_POOL})
  {
    SCOPED_TRACE(ak);
    Kind qk = ak == Kind::SKOLEM_ADD_TO_POOL ? Kind::EXISTS : Kind::FORALL;
    Node closedAnn;
    Node openAnn;
    if (ak == Kind::INST_POOL)
    {
      closedAnn = d_nodeManager->mkNode(ak, pool);
      // Arguments that are not variables are not skipped.
      openAnn = d_nodeManager->mkNode(
          ak, d_nodeManager->mkNode(Kind::SET_SINGLETON, y));
    }
    else
    {
      closedAnn = d_nodeManager->mkNode(ak, x, pool);
      openAnn = d_nodeManager->mkNode(ak, value, pool);
    }
    Node closed = d_nodeManager->mkNode(
        qk,
        bvl,
        body,
        d_nodeManager->mkNode(Kind::INST_PATTERN_LIST, closedAnn));
    Node open = d_nodeManager->mkNode(
        qk, bvl, body, d_nodeManager->mkNode(Kind::INST_PATTERN_LIST, openAnn));

    ASSERT_TRUE(open.getType(true).isBoolean());
    checkFreeVariables(closed, {});
    checkFreeVariables(open, {y});
  }
}

TEST_F(TestNodeBlackNodeAlgorithm, get_symbols1)
{
  // The only symbol in ~x (x is a boolean varible) should be x
  Node x = d_skolemManager->mkDummySkolem("x", d_nodeManager->booleanType());
  Node n = d_nodeManager->mkNode(Kind::NOT, x);
  std::unordered_set<Node> syms;
  getSymbols(n, syms);
  ASSERT_EQ(syms.size(), 1);
  ASSERT_NE(syms.find(x), syms.end());
}

TEST_F(TestNodeBlackNodeAlgorithm, get_symbols2)
{
  // the only symbols in x=y ^ (exists var. var+var = x) are x and y, because
  // "var" is bound.

  // left conjunct
  Node x = d_skolemManager->mkDummySkolem("x", d_nodeManager->integerType());
  Node y = d_skolemManager->mkDummySkolem("y", d_nodeManager->integerType());
  Node left = d_nodeManager->mkNode(Kind::EQUAL, x, y);

  // right conjunct
  Node var = d_nodeManager->mkBoundVar(*d_intTypeNode);
  std::vector<Node> vars;
  vars.push_back(var);
  Node sum = d_nodeManager->mkNode(Kind::ADD, var, var);
  Node qeq = d_nodeManager->mkNode(Kind::EQUAL, x, sum);
  Node bvl = d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, vars);
  Node right = d_nodeManager->mkNode(Kind::EXISTS, bvl, qeq);

  // conjunction
  Node res = d_nodeManager->mkNode(Kind::AND, left, right);

  // symbols
  std::unordered_set<Node> syms;
  getSymbols(res, syms);

  // assertions
  ASSERT_EQ(syms.size(), 2);
  ASSERT_NE(syms.find(x), syms.end());
  ASSERT_NE(syms.find(y), syms.end());
  ASSERT_EQ(syms.find(var), syms.end());
}

TEST_F(TestNodeBlackNodeAlgorithm, get_operators_map)
{
  // map to store result
  std::map<TypeNode, std::unordered_set<Node> > result =
      std::map<TypeNode, std::unordered_set<Node> >();

  // create test formula
  Node x = d_skolemManager->mkDummySkolem("x", d_nodeManager->integerType());
  Node plus = d_nodeManager->mkNode(Kind::ADD, x, x);
  Node mul = d_nodeManager->mkNode(Kind::MULT, x, x);
  Node eq1 = d_nodeManager->mkNode(Kind::EQUAL, plus, mul);

  Node y =
      d_skolemManager->mkDummySkolem("y", d_nodeManager->mkBitVectorType(4));
  Node ext1 = theory::bv::utils::mkExtract(y, 1, 0);
  Node ext2 = theory::bv::utils::mkExtract(y, 3, 2);
  Node eq2 = d_nodeManager->mkNode(Kind::EQUAL, ext1, ext2);

  Node formula = d_nodeManager->mkNode(Kind::AND, eq1, eq2);

  // call function
  expr::getOperatorsMap(formula, result);

  // Verify result
  // We should have only integer, bv and boolean as types
  ASSERT_EQ(result.size(), 3);
  ASSERT_NE(result.find(*d_intTypeNode), result.end());
  ASSERT_NE(result.find(*d_boolTypeNode), result.end());
  ASSERT_NE(result.find(*d_bvTypeNode), result.end());

  // in integers, we should only have plus and mult as operators
  ASSERT_EQ(result[*d_intTypeNode].size(), 2);
  ASSERT_NE(result[*d_intTypeNode].find(d_nodeManager->operatorOf(Kind::ADD)),
            result[*d_intTypeNode].end());
  ASSERT_NE(result[*d_intTypeNode].find(d_nodeManager->operatorOf(Kind::MULT)),
            result[*d_intTypeNode].end());

  // in booleans, we should only have "=" and "and" as an operator.
  ASSERT_EQ(result[*d_boolTypeNode].size(), 2);
  ASSERT_NE(
      result[*d_boolTypeNode].find(d_nodeManager->operatorOf(Kind::EQUAL)),
      result[*d_boolTypeNode].end());
  ASSERT_NE(result[*d_boolTypeNode].find(d_nodeManager->operatorOf(Kind::AND)),
            result[*d_boolTypeNode].end());

  // in bv, we should only have "extract" as an operator.
  ASSERT_EQ(result[*d_boolTypeNode].size(), 2);
  Node extractOp1 =
      d_nodeManager->mkConst<BitVectorExtract>(BitVectorExtract(1, 0));
  Node extractOp2 =
      d_nodeManager->mkConst<BitVectorExtract>(BitVectorExtract(3, 2));
  ASSERT_NE(result[*d_bvTypeNode].find(extractOp1),
            result[*d_bvTypeNode].end());
  ASSERT_NE(result[*d_bvTypeNode].find(extractOp2),
            result[*d_bvTypeNode].end());
}

TEST_F(TestNodeBlackNodeAlgorithm, match)
{
  TypeNode integer = d_nodeManager->integerType();

  Node one = d_nodeManager->mkConstInt(Rational(1));
  Node two = d_nodeManager->mkConstInt(Rational(2));

  Node x = d_nodeManager->mkBoundVar(integer);
  Node a = d_skolemManager->mkDummySkolem("a", integer);

  Node n1 = d_nodeManager->mkNode(Kind::MULT, two, x);
  std::unordered_map<Node, Node> subs;

  // check reflexivity
  ASSERT_TRUE(match(n1, n1, subs));
  ASSERT_EQ(subs.size(), 0);

  Node n2 = d_nodeManager->mkNode(Kind::MULT, two, a);
  subs.clear();

  // check instance
  ASSERT_TRUE(match(n1, n2, subs));
  ASSERT_EQ(subs.size(), 1);
  ASSERT_EQ(subs[x], a);

  // should return false for flipped arguments (match is not symmetric)
  ASSERT_FALSE(match(n2, n1, subs));

  n2 = d_nodeManager->mkNode(Kind::MULT, one, a);

  // should return false since n2 is not an instance of n1
  ASSERT_FALSE(match(n1, n2, subs));

  n2 = d_nodeManager->mkNode(Kind::NONLINEAR_MULT, two, a);

  // should return false for similar operators
  ASSERT_FALSE(match(n1, n2, subs));

  n2 = d_nodeManager->mkNode(Kind::MULT, two, a, one);

  // should return false for different number of arguments
  ASSERT_FALSE(match(n1, n2, subs));

  n1 = x;
  n2 = d_nodeManager->mkConst(true);

  // should return false for different types
  ASSERT_FALSE(match(n1, n2, subs));

  n1 = d_nodeManager->mkNode(Kind::MULT, x, x);
  n2 = d_nodeManager->mkNode(Kind::MULT, two, a);

  // should return false for contradictory substitutions
  ASSERT_FALSE(match(n1, n2, subs));

  n2 = d_nodeManager->mkNode(Kind::MULT, a, a);
  subs.clear();

  // implementation: check if the cache works correctly
  ASSERT_TRUE(match(n1, n2, subs));
  ASSERT_EQ(subs.size(), 1);
  ASSERT_EQ(subs[x], a);
}
}  // namespace test
}  // namespace cvc5::internal
