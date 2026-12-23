/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * White box testing of cvc5::internal::EMatch and cvc5::internal::Pattern.
 */

#include <memory>
#include <utility>
#include <vector>

#include "expr/node_algorithm.h"
#include "smt/env.h"
#include "test.h"
#include "theory/quantifiers/induction/e_match.h"
#include "theory/uf/equality_engine.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace test {

using CandidateCallback = theory::quantifiers::induction::CandidateCallback;
using EMatch = theory::quantifiers::induction::EMatch;

class TrivialCallback : public CandidateCallback
{
 public:
  bool consider(TNode) override { return true; }
};

class TestEMatchWhite : public TestInternal
{
 protected:
  using MaybeSubs = theory::quantifiers::induction::EMatch::MaybeSubs;
  using EqualityEngine = theory::quantifiers::induction::EMatch::EqualityEngine;

  std::unique_ptr<NodeManager> d_nodeManager;
  std::unique_ptr<Options> d_options;
  std::unique_ptr<Env> d_env;
  std::unique_ptr<EqualityEngine> d_ee;
  std::vector<Node> d_reasons;
  std::unique_ptr<TrivialCallback> d_trivialCallback;
  TypeNode d_nat, d_natUnary, d_natBinary, d_int;
  Node d_x, d_y, d_z, d_zero, d_suc, d_plus, d_zeroZeroPlus, d_oneZeroPlus,
      d_zeroZeroPlusSuc, d_zeroOnePlus, d_one, d_oneThreePlus,
      d_zeroThreePlusSuc, d_zeroThreePlus, d_three, d_two, d_v, d_w, d_four,
      d_six, d_nine, d_fourSixNineAdd;

  Node makeSuc(const TNode n)
  {
    return d_nodeManager->mkNode(Kind::APPLY_UF, d_suc, n);
  }

  Node makePlus(const TNode m, const TNode n)
  {
    return d_nodeManager->mkNode(Kind::APPLY_UF, d_plus, m, n);
  }

  Node makeAdd(const std::vector<Node>& arguments)
  {
    return d_nodeManager->mkNode(Kind::ADD, arguments);
  }

  std::vector<Subs> matchPatternWithEqcOf(const TNode pattern,
                                          const TNode eqcMember)
  {
    EMatch eMatch(pattern, d_trivialCallback.get(), d_ee.get());
    eMatch.reset(d_ee->getRepresentative(eqcMember));

    std::vector<Subs> results;
    for (MaybeSubs subs = eMatch.next(); subs; subs = eMatch.next())
    {
      results.push_back(subs.value());
    }

    return results;
  }

  void assertEquality(const TNode lhs, const TNode rhs)
  {
    const Node equality = lhs.eqNode(rhs);
    d_reasons.push_back(equality);
    d_ee->assertEquality(equality, true, equality);
  }

  void SetUp() override
  {
    d_nodeManager = std::make_unique<NodeManager>();
    d_options.reset(new Options());
    d_env.reset(new Env(d_nodeManager.get(), d_options.get()));
    d_ee = std::make_unique<EqualityEngine>(
        *d_env, d_env->getContext(), "TestEMatchWhite", false);
    d_trivialCallback = std::make_unique<TrivialCallback>();

    d_ee->addFunctionKind(Kind::APPLY_UF);
    d_ee->addFunctionKind(Kind::ADD);

    // Declare sort symbols.
    d_nat = d_nodeManager->mkSort("nat");
    d_int = d_nodeManager->integerType();
    d_natUnary = d_nodeManager->mkFunctionType(d_nat, d_nat);
    d_natBinary = d_nodeManager->mkFunctionType({d_nat, d_nat}, d_nat);

    // Declare pattern variables.
    d_v = d_nodeManager->mkBoundVar("v", d_int);
    d_w = d_nodeManager->mkBoundVar("w", d_int);
    d_x = d_nodeManager->mkBoundVar("x", d_nat);
    d_y = d_nodeManager->mkBoundVar("y", d_nat);
    d_z = d_nodeManager->mkBoundVar("z", d_nat);

    // Declare function symbols.
    d_zero = d_nodeManager->mkVar("zero", d_nat);
    d_suc = d_nodeManager->mkVar("suc", d_natUnary);
    d_plus = d_nodeManager->mkVar("plus", d_natBinary);

    // Create terms.
    d_one = makeSuc(d_zero);
    d_two = makeSuc(d_one);
    d_three = makeSuc(d_two);
    d_zeroZeroPlus = makePlus(d_zero, d_zero);
    d_oneZeroPlus = makePlus(d_one, d_zero);
    d_zeroZeroPlusSuc = makeSuc(d_zeroZeroPlus);
    d_zeroOnePlus = makePlus(d_zero, d_one);
    d_oneThreePlus = makePlus(d_one, d_three);
    d_zeroThreePlus = makePlus(d_zero, d_three);
    d_zeroThreePlusSuc = makeSuc(d_zeroThreePlus);
    d_four = d_nodeManager->mkConstInt(Rational(4));
    d_six = d_nodeManager->mkConstInt(Rational(6));
    d_nine = d_nodeManager->mkConstInt(Rational(9));
    d_fourSixNineAdd = makeAdd({d_four, d_six, d_nine});

    // Add terms.
    for (auto term : std::vector<Node>{d_one,
                                       d_two,
                                       d_three,
                                       d_zeroZeroPlus,
                                       d_oneZeroPlus,
                                       d_zeroZeroPlusSuc,
                                       d_zeroOnePlus,
                                       d_oneThreePlus,
                                       d_zeroThreePlus,
                                       d_zeroThreePlusSuc,
                                       d_fourSixNineAdd})
    {
      d_ee->addTerm(term);
    }

    // Add equalities.
    {
      using NodePairs = std::vector<std::pair<Node, Node>>;

      for (auto [lhs, rhs] : NodePairs{{d_zeroZeroPlus, d_zero},
                                       {d_oneZeroPlus, d_zeroZeroPlusSuc},
                                       {d_zeroOnePlus, d_one},
                                       {d_oneThreePlus, d_zeroThreePlusSuc},
                                       {d_zeroThreePlus, d_three}})
      {
        assertEquality(lhs, rhs);
      }
    }
  }

  bool hasSubsWith(const std::vector<Subs>& results,
                   const TNode xIs,
                   const TNode yIs,
                   const TNode zIs)
  {
    bool success = false;
    for (auto subs : results)
    {
      const bool localSuccess = d_ee->areEqual(subs.getSubs(d_x), xIs)
                                && d_ee->areEqual(subs.getSubs(d_y), yIs)
                                && d_ee->areEqual(subs.getSubs(d_z), zIs);

      success = success || localSuccess;
    }

    return success;
  }
};

TEST_F(TestEMatchWhite, next1)
{
  const Node xZeroPlus = makePlus(d_x, d_zero);
  std::vector<Subs> results = matchPatternWithEqcOf(xZeroPlus, d_one);
  ASSERT_TRUE(results.size() == 1
              && d_ee->areEqual(results[0].getSubs(d_x), d_one));
}

TEST_F(TestEMatchWhite, next2)
{
  const Node xYZPlusPlus = makePlus(d_x, makePlus(d_y, d_z));
  std::vector<Subs> results = matchPatternWithEqcOf(xYZPlusPlus, d_one);
  bool success = results.size() == 3
                 && hasSubsWith(results, d_one, d_zero, d_zero)
                 && hasSubsWith(results, d_zero, d_one, d_zero)
                 && hasSubsWith(results, d_zero, d_zero, d_one);
  ASSERT_TRUE(success);
}

TEST_F(TestEMatchWhite, next3)
{
  const Node xXPlus = makePlus(d_x, d_x);
  std::vector<Subs> results = matchPatternWithEqcOf(xXPlus, d_three);
  ASSERT_EQ(results.size(), 0)
      << "Found substitution " << results.at(0).toString();
}

TEST_F(TestEMatchWhite, next4)
{
  const Node vWAdd = makeAdd({d_v, d_w});
  std::vector<Subs> results = matchPatternWithEqcOf(vWAdd, d_fourSixNineAdd);
  ASSERT_EQ(results.size(), 0)
      << "Found substitution " << results.at(0).toString();
}
}  // namespace test
}  // namespace cvc5::internal
