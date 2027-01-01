/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of NonClosedNodeConverter.
 */

#include "expr/array_store_all.h"
#include "expr/node_algorithm.h"
#include "expr/non_closed_node_converter.h"
#include "expr/skolem_manager.h"
#include "options/arrays_options.h"
#include "options/smt_options.h"
#include "test_smt.h"
#include "util/rational.h"
#include "util/uninterpreted_sort_value.h"

using namespace cvc5;

namespace cvc5::internal {
namespace test {

class TestExprWhiteNonClosedNodeConverter : public TestSmt
{
};

TEST_F(TestExprWhiteNonClosedNodeConverter, convert_uninterpreted_sort_values)
{
  Options opts;
  opts.write_smt().produceModels = true;
  Env env(d_nodeManager.get(), &opts);
  NodeManager* nm = env.getNodeManager();

  TypeNode uSort = nm->mkSort("U");
  TypeNode intSort = nm->integerType();
  Node usv0 = nm->mkConst<UninterpretedSortValue>(UninterpretedSortValue(uSort, 0));
  Node usv1 = nm->mkConst<UninterpretedSortValue>(UninterpretedSortValue(uSort, 1));

  // Quantified formula containing an uninterpreted sort value.
  Node x = nm->mkBoundVar("x", uSort);
  Node vl = nm->mkNode(Kind::BOUND_VAR_LIST, {x});
  Node q = nm->mkNode(
      Kind::FORALL,
      {vl, nm->mkNode(Kind::EQUAL, {x, usv0})});

  std::map<TypeNode, std::unordered_set<Node>> domainMap;
  Node converted =
      NonClosedNodeConverter::convertUninterpretedSortValues(env, q, domainMap);
  ASSERT_FALSE(converted.isNull());
  ASSERT_NE(converted, q);
  ASSERT_EQ(converted[0], vl);
  ASSERT_EQ(converted[1][0], x);
  ASSERT_NE(converted[1][1], usv0);
  ASSERT_EQ(converted[1][1].getType(), uSort);
  ASSERT_EQ(domainMap[uSort].size(), 1u);
  ASSERT_TRUE(domainMap[uSort].count(usv0) > 0);

  // Adding a second distinct uninterpreted sort value produces a distinct
  // fresh constant of the same sort.
  Node eq2 = nm->mkNode(Kind::EQUAL, {usv0, usv1});
  domainMap.clear();
  Node convertedEq2 =
      NonClosedNodeConverter::convertUninterpretedSortValues(env, eq2, domainMap);
  ASSERT_FALSE(convertedEq2.isNull());
  ASSERT_NE(convertedEq2[0], convertedEq2[1]);
  ASSERT_EQ(convertedEq2[0], converted[1][1]);
  ASSERT_EQ(domainMap[uSort].size(), 2u);

  // Truly non-closed kinds (e.g. WITNESS or STORE_ALL without --arrays-exp)
  // still return Node::null().
  Node y = nm->mkBoundVar("y", intSort);
  Node witness = nm->mkNode(
      Kind::WITNESS,
      {nm->mkNode(Kind::BOUND_VAR_LIST, {y}),
       nm->mkNode(Kind::EQUAL, {y, nm->mkConstInt(Rational(0))})});
  Node withWitness = nm->mkNode(Kind::AND, {convertedEq2, witness.eqNode(witness)});
  domainMap.clear();
  Node convWitness = NonClosedNodeConverter::convertUninterpretedSortValues(
      env, withWitness, domainMap);
  ASSERT_TRUE(convWitness.isNull());

  TypeNode arrSort = nm->mkArrayType(intSort, intSort);
  Node storeAll = nm->mkConst(ArrayStoreAll(arrSort, nm->mkConstInt(Rational(0))));
  domainMap.clear();
  Node convStoreAll =
      NonClosedNodeConverter::convertUninterpretedSortValues(env, storeAll, domainMap);
  if (!opts.arrays.arraysExp)
  {
    ASSERT_TRUE(convStoreAll.isNull());
  }
}

}  // namespace test
}  // namespace cvc5::internal
