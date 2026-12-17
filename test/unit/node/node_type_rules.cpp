/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Black box testing of type rules for cvc5::Node.
 */

#include <cvc5/cvc5.h>

#include <algorithm>
#include <sstream>
#include <string>
#include <vector>

#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node_manager.h"
#include "expr/type_node.h"
#include "test_node.h"
#include "util/rational.h"
#include "util/string.h"

namespace cvc5::internal {
namespace test {

class TestNodeTestRules : public TestNode
{
 protected:
  TypeNode getTypeConcat(NodeManager* nm, const Node& a, const Node& b)
  {
    Node c = nm->mkNode(Kind::STRING_CONCAT, a, b);
    return c.getTypeOrNull(true);
  }
  /**
   * Checks that n is ill-typed: getTypeOrNull returns the null type without
   * throwing, and getType throws an exception whose message is msg.
   */
  void checkIllTyped(const Node& n, const std::string& msg)
  {
    TypeNode tn;
    EXPECT_NO_THROW(tn = n.getTypeOrNull(true));
    EXPECT_TRUE(tn.isNull());
    try
    {
      n.getType(true);
      ADD_FAILURE() << "expected a type checking exception";
    }
    catch (const TypeCheckingExceptionPrivate& e)
    {
      EXPECT_EQ(e.getMessage(), msg);
    }
  }
};

TEST_F(TestNodeTestRules, gradual_types)
{
  std::unique_ptr<NodeManager> nm(std::make_unique<NodeManager>());
  TypeNode at = nm->mkAbstractType(Kind::ABSTRACT_TYPE);
  TypeNode aseqt = nm->mkAbstractType(Kind::SEQUENCE_TYPE);
  TypeNode intt = nm->integerType();
  TypeNode sit = nm->mkSequenceType(intt);

  SkolemManager* sm = nm->getSkolemManager();
  Node kat = sm->mkDummySkolem("kat", at);
  Node kaseqt = sm->mkDummySkolem("kaseqt", aseqt);
  Node ksit = sm->mkDummySkolem("ksit", sit);
  Node one = nm->mkConstInt(Rational(1));

  TypeNode t1 = getTypeConcat(nm.get(), kat, kat);
  ASSERT_TRUE(t1 == at);
  TypeNode t2 = getTypeConcat(nm.get(), kat, kaseqt);
  ASSERT_TRUE(t2 == aseqt);
  TypeNode t3 = getTypeConcat(nm.get(), kat, ksit);
  ASSERT_TRUE(t3 == sit);
  TypeNode t4 = getTypeConcat(nm.get(), kat, one);
  ASSERT_TRUE(t4.isNull());
}

TEST_F(TestNodeTestRules, pool_annotations)
{
  NodeManager* nm = d_nodeManager.get();
  TypeNode intt = nm->integerType();
  Node x = d_skolemManager->mkDummySkolem("x", intt);
  Node s = d_skolemManager->mkDummySkolem("s", nm->mkSetType(intt));
  Node sb =
      d_skolemManager->mkDummySkolem("sb", nm->mkSetType(nm->booleanType()));
  Node qid = nm->mkConst(String("qid"));
  for (Kind k : {Kind::INST_ADD_TO_POOL, Kind::SKOLEM_ADD_TO_POOL})
  {
    ASSERT_EQ(nm->mkNode(k, x, s).getTypeOrNull(true), nm->instPatternType());
    // the pool is not a set
    checkIllTyped(nm->mkNode(k, x, x), "Expecting a set as argument.");
    // the term does not have the element type of the pool
    checkIllTyped(nm->mkNode(k, x, sb),
                  "Expecting the term of an add-to-pool annotation to have "
                  "the element type of the pool.");
  }
  ASSERT_EQ(nm->mkNode(Kind::INST_POOL, s, sb).getTypeOrNull(true),
            nm->instPatternType());
  checkIllTyped(nm->mkNode(Kind::INST_POOL, s, x),
                "Expecting a set as argument.");
  ASSERT_EQ(nm->mkNode(Kind::INST_ATTRIBUTE, qid, x).getTypeOrNull(true),
            nm->instPatternType());
  checkIllTyped(nm->mkNode(Kind::INST_ATTRIBUTE, x, qid),
                "Expecting a keyword at the head of INST_ATTRIBUTE.");
}

TEST_F(TestNodeTestRules, bv_constant_symbolic)
{
  NodeManager* nm = d_nodeManager.get();
  Node four = nm->mkConstInt(Rational(4));
  Node n = nm->mkNode(Kind::CONST_BITVECTOR_SYMBOLIC, four, four);
  ASSERT_EQ(n.getTypeOrNull(true), nm->mkBitVectorType(4));
  checkIllTyped(
      nm->mkNode(Kind::CONST_BITVECTOR_SYMBOLIC, nm->mkConst(true), four),
      "expecting integer argument to symbolic bitvector constant");
}

TEST_F(TestNodeTestRules, tester_operator)
{
  NodeManager* nm = d_nodeManager.get();
  // D = c(s : Int) | d
  DType dt("D");
  std::shared_ptr<DTypeConstructor> c = std::make_shared<DTypeConstructor>("c");
  c->addArg("s", nm->integerType());
  dt.addConstructor(c);
  std::shared_ptr<DTypeConstructor> d = std::make_shared<DTypeConstructor>("d");
  dt.addConstructor(d);
  TypeNode dtt = nm->mkDatatypeType(dt);
  const DType& dtd = dtt.getDType();
  Node x = d_skolemManager->mkDummySkolem("x", dtt);
  Node f = d_skolemManager->mkDummySkolem(
      "f", nm->mkFunctionType(dtt, nm->booleanType()));
  Node one = nm->mkConstInt(Rational(1));
  Node tester = nm->mkNode(Kind::APPLY_TESTER, dtd[0].getTester(), x);
  ASSERT_EQ(tester.getTypeOrNull(true), nm->booleanType());
  // the operator of a tester application must be a tester
  checkIllTyped(nm->mkNode(Kind::APPLY_TESTER, f, x),
                "expected tester to apply");
  checkIllTyped(nm->mkNode(Kind::APPLY_TESTER, one, x),
                "expected tester to apply");
  checkIllTyped(nm->mkNode(Kind::APPLY_TESTER, dtd[0][0].getSelector(), x),
                "expected tester to apply");
  checkIllTyped(nm->mkNode(Kind::APPLY_TESTER, dtd[0].getConstructor(), x),
                "expected tester to apply");
}

}  // namespace test
}  // namespace cvc5::internal
