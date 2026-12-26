/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for the matching machine of the eager E-matching core.
 */

#include <algorithm>
#include <cstddef>
#include <memory>
#include <new>
#include <string>
#include <utility>
#include <vector>

#include "expr/node.h"
#include "smt/env.h"
#include "smt/env_obj.h"
#include "test_smt.h"
#include "theory/quantifiers/eager/mam.h"
#include "theory/quantifiers/eager/quantifier_manager.h"
#include "theory/quantifiers/eager/smt_context.h"
#include "util/rational.h"
#include "util/resource_manager.h"

namespace cvc5::internal {

using namespace theory::quantifiers::eager;

namespace test {

/** A quantified formula and the terms that its variables are bound to. */
using Match = std::pair<Node, std::vector<Node>>;

/**
 * An SmtContext with the parts that matching uses: the E-graph, relevancy and
 * the quantifiers. The constructor of SmtContext has yet to land, so they are
 * constructed in memory for one. Once it has, this should use that instead.
 */
class MatchContext
{
 public:
  MatchContext(Env& env) : d_ctx(*reinterpret_cast<SmtContext*>(d_mem))
  {
    // its base class, then its members, in the order of SmtContext
    new (d_mem) EnvObj(env);
    new (&d_ctx.d_stats) Statistics(env.getStatisticsRegistry());
    new (&d_ctx.d_trailStack) TrailStack();
    new (&d_ctx.d_prop) PropCore(env, d_ctx, d_ctx.d_stats);
    new (&d_ctx.d_egraph) EGraph(env, d_ctx, d_ctx.d_trailStack, d_ctx.d_stats);
    new (&d_ctx.d_qmanager) QuantifierManager(env, d_ctx);
    d_ctx.d_searching = false;
    d_ctx.d_resourceOut = false;
  }

  ~MatchContext()
  {
    // as SmtContext::flush does
    d_ctx.d_prop.flushRelevancy();
    d_ctx.d_trailStack.reset();
    d_ctx.d_qmanager.~QuantifierManager();
    d_ctx.d_egraph.~EGraph();
    d_ctx.d_prop.~PropCore();
    d_ctx.d_trailStack.~TrailStack();
    d_ctx.d_stats.~Statistics();
    reinterpret_cast<EnvObj*>(d_mem)->EnvObj::~EnvObj();
  }

  /** The matching machine. */
  Mam& getMam() { return *d_ctx.d_qmanager.d_mam; }

  void pushScope() { d_ctx.d_trailStack.pushScope(); }

  /** Pop a scope, as SmtContext::popScope does. */
  void popScope()
  {
    d_ctx.d_qmanager.notifyPop();
    d_ctx.d_trailStack.popScope(1);
    d_ctx.d_prop.notifyPopped();
    d_ctx.d_egraph.clearPendingEqs();
  }

  /** Register the quantified formula q, until this is destroyed. */
  void addQuant(const Node& q) { d_ctx.d_qmanager.add(q, 0); }

  /** Add the patterns of q, which is registered, until the scope is popped. */
  void assertQuant(const Node& q) { d_ctx.d_qmanager.notifyAssigned(q); }

  /** Make the enodes of n and its subterms, which are not relevant yet. */
  ENode* mkENode(const Node& n)
  {
    ENode* e = d_ctx.d_egraph.findENode(n);
    if (e == nullptr)
    {
      for (const Node& nc : n)
      {
        mkENode(nc);
      }
      e = d_ctx.d_egraph.mkENode(
          n, 0, false, false, true, d_ctx.getScopeLevel());
    }
    return e;
  }

  /** Make n and its subterms relevant, until the scope is popped. */
  void addTerm(const Node& n)
  {
    mkENode(n);
    d_ctx.d_prop.markAsRelevant(n);
  }

  /** Merge the classes of a and b, until the scope is popped. */
  void merge(const Node& a, const Node& b)
  {
    d_ctx.d_egraph.pushEq(mkENode(a), mkENode(b));
    EXPECT_TRUE(d_ctx.d_egraph.propagateEqs());
  }

  /** The term that represents the class of n in the matches. */
  Node getRep(const Node& n) { return mkENode(n)->getRoot()->getExpr(); }

  /** Run the machine, and return the matches that are new, sorted. */
  std::vector<Match> match()
  {
    getMam().match();
    EXPECT_FALSE(getMam().hasWork());
    std::vector<Match> matches;
    auto& queue = d_ctx.d_qmanager.d_queue.d_newEntries;
    for (; !queue.empty(); queue.pop())
    {
      const Fingerprint* f = queue.front().d_qb;
      std::vector<Node> terms;
      for (size_t i = 0, n = f->getNumArgs(); i < n; ++i)
      {
        terms.push_back(getRep(f->getArg(i)->getExpr()));
      }
      matches.emplace_back(f->getQuantifier(), terms);
    }
    std::sort(matches.begin(), matches.end());
    return matches;
  }

 private:
  /** The memory for the context. */
  alignas(SmtContext) std::byte d_mem[sizeof(SmtContext)];
  /** The context, of which only some members are constructed. */
  SmtContext& d_ctx;
};

class TestTheoryWhiteQuantifiersEagerMam : public TestSmt
{
 protected:
  /** The arity of the function symbol of the patterns of checkPatterns. */
  static constexpr size_t s_arity = 4;

  void SetUp() override
  {
    TestSmt::SetUp();
    d_int = d_nodeManager->integerType();
    d_qn = std::make_unique<QuantifierNormalizer>(d_nodeManager.get());
    d_x = d_qn->mkVar(0, d_int);
    d_y = d_qn->mkVar(1, d_int);
    d_z = d_qn->mkVar(2, d_int);
    d_a = d_nodeManager->mkVar("a", d_int);
    d_b = d_nodeManager->mkVar("b", d_int);
    d_c = d_nodeManager->mkVar("c", d_int);
    d_d = d_nodeManager->mkVar("d", d_int);
  }

  void TearDown() override
  {
    d_x = d_y = d_z = d_a = d_b = d_c = d_d = Node::null();
    d_qn.reset();
    d_int = TypeNode::null();
    TestSmt::TearDown();
  }

  /** The environment. */
  Env& getEnv() { return d_slvEngine->getEnv(); }

  /** A function symbol with the given number of integer arguments. */
  Node mkFun(const std::string& name, size_t arity)
  {
    return d_nodeManager->mkVar(
        name,
        d_nodeManager->mkFunctionType(std::vector<TypeNode>(arity, d_int),
                                      d_int));
  }

  /** The application of f to args. */
  Node mkApp(const Node& f, std::vector<Node> args)
  {
    args.insert(args.begin(), f);
    return d_nodeManager->mkNode(Kind::APPLY_UF, args);
  }

  /**
   * A quantified formula over vars with the multi-pattern mp. Those with
   * different ids are different.
   */
  Node mkQuant(const std::vector<Node>& vars,
               const std::vector<Node>& mp,
               size_t id = 0)
  {
    return d_nodeManager->mkNode(
        Kind::FORALL,
        d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, vars),
        vars[0].eqNode(d_nodeManager->mkConstInt(Rational(id))),
        d_nodeManager->mkNode(Kind::INST_PATTERN_LIST,
                              d_nodeManager->mkNode(Kind::INST_PATTERN, mp)));
  }

  /** Whether the machine takes the multi-pattern mp of a formula over vars. */
  bool takesPattern(const std::vector<Node>& vars, const std::vector<Node>& mp)
  {
    Node q = mkQuant(vars, mp);
    MatchContext mc(getEnv());
    mc.getMam().addPattern(q, q[2][0]);
    return mc.getMam().hasWork();
  }

  /**
   * Check that the matches of patterns are right for all arguments, both if
   * the patterns are added first, in the given order, and if the terms are. A
   * pattern is given by the indices of the variables that are its arguments,
   * where the variables with smaller indices occur too.
   */
  void checkPatterns(const std::vector<std::vector<uint32_t>>& patterns)
  {
    Node f = mkFun("f", s_arity);
    std::vector<Node> consts{d_a, d_b, d_c, d_d};
    ASSERT_EQ(consts.size(), s_arity);
    std::vector<Node> quants;
    for (const std::vector<uint32_t>& pattern : patterns)
    {
      ASSERT_EQ(pattern.size(), s_arity);
      std::vector<Node> args;
      std::vector<Node> vars(*std::max_element(pattern.begin(), pattern.end())
                             + 1);
      for (uint32_t v : pattern)
      {
        vars[v] = d_qn->mkVar(v, d_int);
        args.push_back(vars[v]);
      }
      quants.push_back(mkQuant(vars, {mkApp(f, args)}, quants.size()));
    }

    // all arguments, up to renaming their classes
    std::vector<Node> terms;
    std::vector<Match> expected;
    size_t numTerms = 1;
    for (size_t i = 0; i < s_arity; ++i)
    {
      numTerms *= s_arity;
    }
    for (size_t k = 0; k < numTerms; ++k)
    {
      std::vector<Node> args;
      for (size_t i = 0, rest = k; i < s_arity; ++i, rest /= s_arity)
      {
        args.push_back(consts[rest % s_arity]);
      }
      terms.push_back(mkApp(f, args));
      for (size_t j = 0; j < patterns.size(); ++j)
      {
        std::vector<Node> bindings(quants[j][0].getNumChildren());
        bool isMatch = true;
        for (size_t i = 0; i < s_arity; ++i)
        {
          Node& binding = bindings[patterns[j][i]];
          isMatch = isMatch && (binding.isNull() || binding == args[i]);
          binding = args[i];
        }
        if (isMatch)
        {
          expected.emplace_back(quants[j], bindings);
        }
      }
    }
    std::sort(expected.begin(), expected.end());

    for (bool termsFirst : {false, true})
    {
      MatchContext mc(getEnv());
      for (const Node& q : quants)
      {
        mc.addQuant(q);
      }
      for (bool addTerms : {termsFirst, !termsFirst})
      {
        EXPECT_TRUE(mc.match().empty());
        for (const Node& n : addTerms ? terms : quants)
        {
          addTerms ? mc.addTerm(n) : mc.assertQuant(n);
        }
      }
      EXPECT_EQ(mc.match(), expected) << "for termsFirst=" << termsFirst;
    }
  }

  /**
   * Check for which arguments i and j the pattern (g x y (k x y)) matches
   * (g i j (k args)), where all arguments are constants. It should be the pairs
   * in expected.
   */
  void checkIsCgr(Kind k,
                  const std::vector<Node>& args,
                  const std::vector<std::vector<Node>>& expected)
  {
    Node g = mkFun("g", 3);
    Node app = d_nodeManager->mkNode(k, args);
    Node q = mkQuant(
        {d_x, d_y}, {mkApp(g, {d_x, d_y, d_nodeManager->mkNode(k, d_x, d_y)})});
    MatchContext mc(getEnv());
    mc.addQuant(q);
    mc.assertQuant(q);
    for (const Node& i : {d_a, d_b, d_c})
    {
      for (const Node& j : {d_a, d_b, d_c})
      {
        mc.addTerm(mkApp(g, {i, j, app}));
      }
    }
    std::vector<Match> matches;
    for (const std::vector<Node>& bindings : expected)
    {
      matches.emplace_back(q, bindings);
    }
    EXPECT_EQ(mc.match(), matches) << "for " << app;
  }

  /**
   * Add a pattern (+ (f_0 x) (f_1 y) ... (f_{n-1} y)) for each n in numArgs, in
   * this order, where the numbers are distinct and at least two. Check that
   * each of them matches, until it is popped.
   */
  void checkNumArgs(const std::vector<size_t>& numArgs)
  {
    std::vector<Node> fs;
    std::vector<Node> quants;
    // the arguments of the term that each pattern matches, and the match
    std::vector<std::vector<Node>> args;
    std::vector<std::vector<Match>> expected;
    std::vector<Match> allExpected;
    for (size_t n : numArgs)
    {
      std::vector<Node> pargs;
      args.emplace_back();
      for (size_t i = 0; i < n; ++i)
      {
        if (i == fs.size())
        {
          fs.push_back(mkFun("f_" + std::to_string(i), 1));
        }
        pargs.push_back(mkApp(fs[i], {i == 0 ? d_x : d_y}));
        args.back().push_back(mkApp(fs[i], {i == 0 ? d_a : d_b}));
      }
      quants.push_back(
          mkQuant({d_x, d_y}, {d_nodeManager->mkNode(Kind::ADD, pargs)}));
      expected.push_back({{quants.back(), {d_a, d_b}}});
      allExpected.push_back(expected.back()[0]);
    }
    std::sort(allExpected.begin(), allExpected.end());

    MatchContext mc(getEnv());
    for (const Node& q : quants)
    {
      mc.addQuant(q);
    }
    mc.pushScope();
    for (const Node& q : quants)
    {
      mc.assertQuant(q);
    }
    EXPECT_TRUE(mc.match().empty());
    for (size_t k = 0; k < quants.size(); ++k)
    {
      mc.pushScope();
      mc.addTerm(d_nodeManager->mkNode(Kind::ADD, args[k]));
      EXPECT_EQ(mc.match(), expected[k]);
      mc.popScope();
      // the same if an argument only matches after a merge
      for (size_t i = 0; i < args[k].size(); ++i)
      {
        std::vector<Node> margs = args[k];
        margs[i] = d_c;
        mc.pushScope();
        mc.addTerm(d_nodeManager->mkNode(Kind::ADD, margs));
        mc.addTerm(args[k][i]);
        EXPECT_TRUE(mc.match().empty());
        mc.merge(d_c, args[k][i]);
        EXPECT_EQ(mc.match(), expected[k]) << "for argument " << i;
        mc.popScope();
      }
    }
    mc.popScope();
    for (const std::vector<Node>& targs : args)
    {
      mc.addTerm(d_nodeManager->mkNode(Kind::ADD, targs));
    }
    EXPECT_TRUE(mc.match().empty());
    // the terms exist when the patterns are added again
    for (const Node& q : quants)
    {
      mc.assertQuant(q);
    }
    EXPECT_EQ(mc.match(), allExpected);
  }

  /**
   * Check that the multi-pattern mp over vars does not match terms until a and
   * b are merged, and binds the variables to bindings then.
   */
  void checkMerge(const std::vector<Node>& vars,
                  const std::vector<Node>& mp,
                  const std::vector<Node>& terms,
                  const std::vector<Node>& bindings)
  {
    Node q = mkQuant(vars, mp);
    MatchContext mc(getEnv());
    mc.addQuant(q);
    mc.assertQuant(q);
    for (const Node& t : terms)
    {
      mc.addTerm(t);
    }
    EXPECT_TRUE(mc.match().empty()) << "for " << q;
    mc.merge(d_a, d_b);
    std::vector<Node> reps;
    for (const Node& b : bindings)
    {
      reps.push_back(mc.getRep(b));
    }
    EXPECT_EQ(mc.match(), (std::vector<Match>{{q, reps}})) << "for " << q;
  }

  TypeNode d_int;
  /** Makes the variables. */
  std::unique_ptr<QuantifierNormalizer> d_qn;
  /** The first variables of a quantified formula. */
  Node d_x, d_y, d_z;
  /** Constants. */
  Node d_a, d_b, d_c, d_d;
};

TEST_F(TestTheoryWhiteQuantifiersEagerMam, insert_shared_compare)
{
  // f(X, X, X, X) shares both comparisons of f(X, X, Y, Y), and still has to
  // compare the first argument with the third
  checkPatterns({{0, 0, 1, 1}, {0, 0, 0, 0}});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, insert_shared_compare_reordered)
{
  // f(X, Y, Z, Z) moves the comparison of the last two arguments above that of
  // the first two, so the last pattern shares it first. It then has to share
  // the comparison of the first argument with the third too.
  checkPatterns({{0, 0, 1, 1}, {0, 0, 0, 0}, {0, 1, 2, 2}, {0, 0, 0, 0}});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, is_cgr_commutative)
{
  // the arguments of a commutative application may be in either order
  checkIsCgr(Kind::ADD, {d_a, d_b}, {{d_a, d_b}, {d_b, d_a}});
  checkIsCgr(Kind::ADD, {d_a, d_a}, {{d_a, d_a}});
  checkIsCgr(Kind::SUB, {d_a, d_b}, {{d_a, d_b}});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, can_compile)
{
  // the instructions have 16 bits for the number of arguments
  std::vector<Node> vars;
  for (uint32_t i = 0; i < 65535; ++i)
  {
    vars.push_back(d_qn->mkVar(i, d_int));
  }
  std::vector<Node> args = vars;
  EXPECT_TRUE(takesPattern(vars, {d_nodeManager->mkNode(Kind::ADD, args)}));
  args.push_back(d_x);
  EXPECT_FALSE(takesPattern(vars, {d_nodeManager->mkNode(Kind::ADD, args)}));
  // y is not bound
  EXPECT_FALSE(
      takesPattern({d_x, d_y}, {d_nodeManager->mkNode(Kind::ADD, d_x, d_x)}));
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, can_compile_equality)
{
  Node k =
      d_nodeManager->mkVar("k",
                           d_nodeManager->mkFunctionType(
                               {d_nodeManager->booleanType(), d_int}, d_int));
  // the E-graph does not collect the equalities that may match (= x y)
  EXPECT_FALSE(takesPattern({d_x, d_y}, {mkApp(k, {d_x.eqNode(d_y), d_x})}));
  EXPECT_TRUE(takesPattern(
      {d_x, d_y},
      {mkApp(k, {d_nodeManager->mkNode(Kind::LT, d_x, d_y), d_x})}));
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, can_compile_variable_operator)
{
  TypeNode ft = d_nodeManager->mkFunctionType(d_int, d_int);
  Node f = d_qn->mkVar(0, ft);
  Node g = d_nodeManager->mkVar("g", ft);
  Node h = d_nodeManager->mkVar("h", d_nodeManager->mkFunctionType(ft, d_int));
  Node hf = d_nodeManager->mkNode(Kind::APPLY_UF, h, f);
  // f is bound by (h f), but no ground term has the operator f
  EXPECT_FALSE(takesPattern({f, d_y}, {mkApp(f, {d_y}), hf}));
  EXPECT_TRUE(takesPattern({f, d_y}, {mkApp(g, {d_y}), hf}));
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, index_num_args)
{
  // the patterns share a symbol, and the paths from their common arguments
  checkNumArgs({2, 3});
  checkNumArgs({3, 2});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, merge_repeated_variable)
{
  Node f = mkFun("f", 1);
  Node g = mkFun("g", 2);
  Node h = mkFun("h", 1);
  // the occurrences of x have parents with different symbols, and the same one
  checkMerge({d_x},
             {mkApp(g, {mkApp(f, {d_x}), mkApp(h, {d_x})})},
             {mkApp(g, {mkApp(f, {d_a}), mkApp(h, {d_b})})},
             {d_a});
  checkMerge({d_x},
             {mkApp(g, {mkApp(f, {d_x}), mkApp(f, {d_x})})},
             {mkApp(g, {mkApp(f, {d_a}), mkApp(f, {d_b})})},
             {d_a});
  // they are in different patterns
  checkMerge({d_x, d_y, d_z},
             {mkApp(g, {d_x, d_y}), mkApp(g, {d_y, d_z})},
             {mkApp(g, {d_c, d_a}), mkApp(g, {d_b, d_d})},
             {d_c, d_a, d_d});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, relevancy_and_pop)
{
  Node f = mkFun("f", 1);
  Node fa = mkApp(f, {d_a});
  Node q = mkQuant({d_x}, {mkApp(f, {d_x})});
  std::vector<Match> expected{{q, {d_a}}};
  MatchContext mc(getEnv());
  mc.addQuant(q);
  mc.assertQuant(q);
  // only the relevant terms match
  mc.mkENode(fa);
  EXPECT_TRUE(mc.match().empty());
  // a pop discards the candidates
  mc.pushScope();
  mc.addTerm(fa);
  EXPECT_TRUE(mc.getMam().hasWork());
  mc.popScope();
  EXPECT_FALSE(mc.getMam().hasWork());
  // a match is found again after a pop, but only once until then
  mc.pushScope();
  mc.addTerm(fa);
  EXPECT_EQ(mc.match(), expected);
  mc.assertQuant(q);
  EXPECT_TRUE(mc.match().empty());
  mc.popScope();
  mc.addTerm(fa);
  EXPECT_EQ(mc.match(), expected);
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, interrupt)
{
  std::vector<Node> quants;
  std::vector<Node> terms;
  std::vector<Match> expected;
  for (const char* name : {"f", "g"})
  {
    Node f = mkFun(name, 1);
    quants.push_back(mkQuant({d_x}, {mkApp(f, {d_x})}));
    terms.push_back(mkApp(f, {d_a}));
    expected.push_back({quants.back(), {d_a}});
  }
  std::sort(expected.begin(), expected.end());
  ResourceManager* rm = getEnv().getResourceManager();
  rm->setTerminator([]() { return true; });
  for (bool termsFirst : {false, true})
  {
    for (uint64_t n = 0; n < 8; ++n)
    {
      MatchContext mc(getEnv());
      for (const Node& q : quants)
      {
        mc.addQuant(q);
      }
      for (bool addTerms : {termsFirst, !termsFirst})
      {
        for (const Node& t : addTerms ? terms : quants)
        {
          addTerms ? mc.addTerm(t) : mc.assertQuant(t);
        }
      }
      // interrupt the machine at the check of the limits after the n-th one
      rm->beginCall();
      rm->d_terminatorChecks = ResourceManager::TERMINATOR_POLL_INTERVAL - n;
      mc.getMam().match();
      EXPECT_TRUE(n > 0 || mc.getMam().hasWork());
      rm->refresh();
      EXPECT_EQ(mc.match(), expected)
          << "for n=" << n << " termsFirst=" << termsFirst;
    }
  }
}

}  // namespace test
}  // namespace cvc5::internal
