/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for strings inference proof reconstruction.
 */

#include <algorithm>

#include "proof/proof.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "test_smt.h"
#include "theory/strings/infer_proof_cons.h"
#include "util/string.h"

namespace cvc5::internal {
namespace test {

using theory::InferenceId;
using theory::strings::InferProofCons;

class TestTheoryBlackStringsInferProofCons : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();
    TypeNode st = d_nodeManager->stringType();
    d_a = d_nodeManager->mkDummySkolem("a", st);
    d_b = d_nodeManager->mkDummySkolem("b", st);
    d_c = d_nodeManager->mkDummySkolem("c", st);
    d_d = d_nodeManager->mkDummySkolem("d", st);
    d_x = d_nodeManager->mkDummySkolem("x", st);
    d_y = d_nodeManager->mkDummySkolem("y", st);
    d_emp = d_nodeManager->mkConst(String(""));
  }

  Node concat(const std::vector<Node>& children, bool reverse = false)
  {
    std::vector<Node> cs(children);
    if (reverse)
    {
      std::reverse(cs.begin(), cs.end());
    }
    return d_nodeManager->mkNode(Kind::STRING_CONCAT, cs);
  }

  void check(InferenceId id,
             Node conc,
             const std::vector<Node>& exp,
             bool reverse = false)
  {
    Env& env = d_slvEngine->getEnv();
    CDProof cdp(env);
    ASSERT_TRUE(InferProofCons::convert(env, id, reverse, conc, exp, &cdp));
    std::shared_ptr<ProofNode> pf = cdp.getProofFor(conc);
    ASSERT_NE(pf, nullptr);
    ASSERT_EQ(pf->getResult(), conc);
    std::vector<std::shared_ptr<ProofNode>> trusted;
    expr::getSubproofRule(pf, ProofRule::TRUST, trusted);
    ASSERT_TRUE(trusted.empty());
    std::vector<Node> assumptions;
    expr::getFreeAssumptions(pf.get(), assumptions);
    for (const Node& a : assumptions)
    {
      ASSERT_NE(std::find(exp.begin(), exp.end(), a), exp.end()) << a;
    }
  }

  Node d_a, d_b, d_c, d_d, d_x, d_y, d_emp;
};

TEST_F(TestTheoryBlackStringsInferProofCons, cycle_variable_representative)
{
  Node n = concat({d_a, d_b});
  check(InferenceId::STRINGS_I_CYCLE,
        d_b.eqNode(d_emp),
        {d_a.eqNode(d_x), d_x.eqNode(n)});
}

TEST_F(TestTheoryBlackStringsInferProofCons, cycle_concat_representative)
{
  Node n = concat({d_a, d_b});
  check(InferenceId::STRINGS_I_CYCLE,
        d_b.eqNode(d_emp),
        {d_a.eqNode(n), n.eqNode(n)});
}

TEST_F(TestTheoryBlackStringsInferProofCons, cycle_component_representative)
{
  Node n = concat({d_a, d_b});
  check(InferenceId::STRINGS_I_CYCLE,
        d_b.eqNode(d_emp),
        {d_a.eqNode(d_a), d_a.eqNode(n)});
}

TEST_F(TestTheoryBlackStringsInferProofCons, cycle_multiple_edges)
{
  Node n = concat({d_a, d_b});
  Node m = concat({d_c, d_d});
  check(InferenceId::STRINGS_I_CYCLE,
        d_b.eqNode(d_emp),
        {d_c.eqNode(d_x), d_y.eqNode(m), d_a.eqNode(d_y), d_x.eqNode(n)});
}

TEST_F(TestTheoryBlackStringsInferProofCons, cycle_repeated_component)
{
  Node n = concat({d_a, d_b, d_a});
  check(InferenceId::STRINGS_I_CYCLE,
        d_b.eqNode(d_emp),
        {d_a.eqNode(d_x), d_x.eqNode(n)});
}

TEST_F(TestTheoryBlackStringsInferProofCons, cycle_empty_component_symmetry)
{
  Node premise = concat({d_a, d_a}).eqNode(d_emp);
  check(InferenceId::STRINGS_I_CYCLE_E, d_a.eqNode(d_emp), {premise});
  check(InferenceId::STRINGS_I_CYCLE_E, d_emp.eqNode(d_a), {premise});
}

TEST_F(TestTheoryBlackStringsInferProofCons, flat_endpoint_repeated_component)
{
  for (bool reverse : {false, true})
  {
    Node n = concat({d_a, d_a}, reverse);
    Node m = concat({d_b, d_c}, reverse);
    check(InferenceId::STRINGS_F_ENDPOINT_EQ,
          d_a.eqNode(d_c),
          {d_a.eqNode(d_b), n.eqNode(m)},
          reverse);
  }
}

TEST_F(TestTheoryBlackStringsInferProofCons, flat_unify_repeated_component)
{
  Node len = d_nodeManager->mkNode(Kind::STRING_LENGTH, d_a)
                 .eqNode(d_nodeManager->mkNode(Kind::STRING_LENGTH, d_c));
  for (bool reverse : {false, true})
  {
    Node n = concat({d_a, d_a, d_x}, reverse);
    Node m = concat({d_b, d_c, d_y}, reverse);
    check(InferenceId::STRINGS_F_UNIFY,
          d_a.eqNode(d_c),
          {d_a.eqNode(d_b), d_b.eqNode(d_d), n.eqNode(m), len},
          reverse);
  }
}

TEST_F(TestTheoryBlackStringsInferProofCons, flat_empty_component)
{
  for (bool reverse : {false, true})
  {
    Node n = concat({d_a, d_x, d_a}, reverse);
    Node m = concat({d_b, d_c}, reverse);
    check(InferenceId::STRINGS_F_ENDPOINT_EQ,
          d_a.eqNode(d_c),
          {d_a.eqNode(d_b), d_x.eqNode(d_emp), n.eqNode(m)},
          reverse);
  }
}

TEST_F(TestTheoryBlackStringsInferProofCons, flat_const_duplicate_lhs)
{
  Node b = d_nodeManager->mkConst(String("b"));
  Node c = d_nodeManager->mkConst(String("c"));
  for (bool reverse : {false, true})
  {
    Node n = concat({d_a, d_a}, reverse);
    Node m = concat({d_b, c}, reverse);
    check(InferenceId::STRINGS_F_CONST,
          d_nodeManager->mkConst(false),
          {d_a.eqNode(b), d_a.eqNode(d_b), n.eqNode(m)},
          reverse);
  }
}

TEST_F(TestTheoryBlackStringsInferProofCons, flat_const_concat)
{
  Node a = d_nodeManager->mkConst(String("a"));
  Node b = d_nodeManager->mkConst(String("b"));
  Node c = d_nodeManager->mkConst(String("c"));
  for (bool reverse : {false, true})
  {
    Node n = concat({d_x, d_x}, reverse);
    Node m = concat({d_y, c}, reverse);
    check(InferenceId::STRINGS_F_CONST,
          d_nodeManager->mkConst(false),
          {d_a.eqNode(a),
           d_b.eqNode(b),
           d_x.eqNode(concat({d_a, d_b})),
           d_x.eqNode(d_y),
           n.eqNode(m)},
          reverse);
  }
}

TEST_F(TestTheoryBlackStringsInferProofCons, flat_const_overlapping_equalities)
{
  Node b = d_nodeManager->mkConst(String("b"));
  Node c = d_nodeManager->mkConst(String("c"));
  for (bool reverse : {false, true})
  {
    Node n = concat({d_a, d_a, d_c, d_d}, reverse);
    Node m = concat({d_b, d_c, d_b, c}, reverse);
    check(InferenceId::STRINGS_F_CONST,
          d_nodeManager->mkConst(false),
          {d_d.eqNode(b),
           d_a.eqNode(d_b),
           d_a.eqNode(d_c),
           d_c.eqNode(d_b),
           n.eqNode(m)},
          reverse);
  }
}

}  // namespace test
}  // namespace cvc5::internal
