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
#include <utility>
#include <vector>

#include "expr/node.h"
#include "smt/env.h"
#include "test_smt.h"
// The compiler and the interpreter are local to mam.cpp, which does not
// implement Mam yet. Once it does, these tests should use that instead. Until
// then, ignore that MamImpl has members whose types are local to a file that is
// included.
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wsubobject-linkage"
#endif
#include "theory/quantifiers/eager/mam.cpp"
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic pop
#endif

namespace cvc5::internal {

using namespace theory::quantifiers::eager;

namespace test {

/** A quantified formula and the arguments that its variables are bound to. */
using Match = std::pair<Node, std::vector<uint32_t>>;

class TestTheoryWhiteQuantifiersEagerMam : public TestSmt
{
 protected:
  /** The arity of the function symbol of the patterns. */
  static constexpr size_t s_arity = 4;

  void SetUp() override
  {
    TestSmt::SetUp();
    d_int = d_nodeManager->integerType();
    d_f =
        d_nodeManager->mkVar("f",
                             d_nodeManager->mkFunctionType(
                                 std::vector<TypeNode>(s_arity, d_int), d_int));
  }

  /**
   * Add the matches that the code from instr finds to matches. The code is for
   * patterns whose arguments are variables, and regs[i] identifies the class
   * of the i-th argument of the candidate, for i > 0.
   */
  void run(const Instr* instr,
           const std::vector<uint32_t>& regs,
           std::vector<Match>& matches)
  {
    for (; instr != nullptr; instr = instr->d_next)
    {
      switch (instr->d_opcode)
      {
        case INIT:
        case NOOP: break;
        case CHOOSE:
          if (static_cast<const Choose*>(instr)->d_alt != nullptr)
          {
            run(static_cast<const Choose*>(instr)->d_alt, regs, matches);
          }
          break;
        case COMPARE:
        {
          const Compare* cmp = static_cast<const Compare*>(instr);
          if (regs[cmp->d_reg1] != regs[cmp->d_reg2])
          {
            return;
          }
          break;
        }
        case YIELD:
        {
          const Yield* y = static_cast<const Yield*>(instr);
          std::vector<uint32_t> bindings;
          for (uint16_t i = 0; i < y->d_numBindings; ++i)
          {
            bindings.push_back(regs[y->bindingsPtr()[i]]);
          }
          matches.emplace_back(y->d_qa, bindings);
          break;
        }
        default: FAIL() << "unexpected opcode " << instr->d_opcode;
      }
    }
  }

  /**
   * Compile patterns into one code tree, in the given order, and check that it
   * finds the right matches for all arguments. A pattern is given by the
   * indices of the variables that are its arguments, where the variables with
   * smaller indices occur too.
   */
  void checkTree(const std::vector<std::vector<uint32_t>>& patterns)
  {
    // The compiler only uses the context and the quantifier manager for ground
    // subterms, which the patterns do not have. They cannot be constructed
    // yet, so these are references to memory for them.
    alignas(SmtContext) std::byte ctxMem[sizeof(SmtContext)];
    alignas(QuantifierManager) std::byte qmMem[sizeof(QuantifierManager)];
    SmtContext& ctx = *reinterpret_cast<SmtContext*>(ctxMem);
    QuantifierManager& qm = *reinterpret_cast<QuantifierManager*>(qmMem);

    Env& env = d_slvEngine->getEnv();
    Statistics stats(env.getStatisticsRegistry());
    // the trail refers to the tree, so it is destroyed first
    std::unique_ptr<CodeTree> tree;
    TrailStack trail;
    EGraph egraph(env, ctx, trail, stats);
    LabelHasher hasher(egraph);
    CodeTreeManager ctm(hasher, trail);
    Compiler compiler(ctx, qm, ctm, hasher);
    QuantifierNormalizer qn(d_nodeManager.get());

    std::vector<Node> quants;
    for (const std::vector<uint32_t>& pattern : patterns)
    {
      ASSERT_EQ(pattern.size(), s_arity);
      std::vector<Node> children{d_f};
      for (uint32_t v : pattern)
      {
        children.push_back(qn.mkVar(v, d_int));
      }
      std::vector<Node> vars;
      for (uint32_t i = 0, n = numVars(pattern); i < n; ++i)
      {
        vars.push_back(qn.mkVar(i, d_int));
      }
      Node p = d_nodeManager->mkNode(Kind::APPLY_UF, children);
      Node mp = d_nodeManager->mkNode(Kind::INST_PATTERN, p);
      Node q = d_nodeManager->mkNode(
          Kind::FORALL,
          d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, vars),
          p.eqNode(vars[0]),
          d_nodeManager->mkNode(Kind::INST_PATTERN_LIST, mp));
      quants.push_back(q);
      if (tree == nullptr)
      {
        tree.reset(compiler.mkTree(q, mp, 0, false));
      }
      else
      {
        compiler.insert(tree.get(), q, mp, 0, false);
      }
    }

    // all arguments, up to renaming their classes
    size_t numArgs = 1;
    for (size_t i = 0; i < s_arity; ++i)
    {
      numArgs *= s_arity;
    }
    for (size_t k = 0; k < numArgs; ++k)
    {
      std::vector<uint32_t> regs(tree->getNumRegs(), 0);
      for (size_t i = 0, rest = k; i < s_arity; ++i, rest /= s_arity)
      {
        regs[i + 1] = static_cast<uint32_t>(rest % s_arity);
      }
      std::vector<Match> expected;
      for (size_t j = 0; j < patterns.size(); ++j)
      {
        std::vector<uint32_t> bindings(numVars(patterns[j]));
        for (size_t i = 0; i < s_arity; ++i)
        {
          bindings[patterns[j][i]] = regs[i + 1];
        }
        bool isMatch = true;
        for (size_t i = 0; i < s_arity; ++i)
        {
          isMatch = isMatch && bindings[patterns[j][i]] == regs[i + 1];
        }
        if (isMatch)
        {
          expected.emplace_back(quants[j], bindings);
        }
      }
      std::vector<Match> matches;
      run(tree->getRoot(), regs, matches);
      std::sort(expected.begin(), expected.end());
      std::sort(matches.begin(), matches.end());
      EXPECT_EQ(matches, expected)
          << "for the arguments " << regs[1] << " " << regs[2] << " " << regs[3]
          << " " << regs[4];
    }
  }

  /**
   * Check for which arguments IS_CGR finds the application of k to the
   * variables with indices args.first and args.second, among three variables.
   * It should be the pairs of indices in expected.
   */
  void checkIsCgr(Kind k,
                  std::pair<size_t, size_t> args,
                  const std::vector<std::pair<size_t, size_t>>& expected)
  {
    // As in checkTree, but the interpreter also gets the E-graph from the
    // context, so that is constructed in the memory for it.
    alignas(SmtContext) std::byte ctxMem[sizeof(SmtContext)];
    alignas(QuantifierManager) std::byte qmMem[sizeof(QuantifierManager)];
    SmtContext& ctx = *reinterpret_cast<SmtContext*>(ctxMem);
    QuantifierManager& qm = *reinterpret_cast<QuantifierManager*>(qmMem);

    Env& env = d_slvEngine->getEnv();
    Statistics stats(env.getStatisticsRegistry());
    TrailStack trail;
    EGraph* egraph = new (&ctx.getEGraph()) EGraph(env, ctx, trail, stats);
    {
      LabelHasher hasher(*egraph);
      CodeTreeManager ctm(hasher, trail);
      Interpreter interpreter(ctx, qm);

      std::vector<Node> vars;
      std::vector<ENode*> enodes;
      for (const char* name : {"a", "b", "c"})
      {
        vars.push_back(d_nodeManager->mkVar(name, d_int));
        enodes.push_back(
            egraph->mkENode(vars.back(), 0, false, false, true, 0));
      }
      Node app = d_nodeManager->mkNode(k, vars[args.first], vars[args.second]);
      ENode* e = egraph->mkENode(app, 0, false, false, true, 0);

      // register 0 holds the application, and 1 and 2 the arguments
      std::vector<uint32_t> iregs{1, 2};
      const IsCgr* instr = ctm.mkIsCgr(getDecl(app), 0, 2, iregs.data());
      std::vector<std::pair<size_t, size_t>> found;
      for (size_t i = 0; i < enodes.size(); ++i)
      {
        for (size_t j = 0; j < enodes.size(); ++j)
        {
          interpreter.d_registers = {e, enodes[i], enodes[j]};
          if (interpreter.execIsCgr(instr))
          {
            found.emplace_back(i, j);
          }
        }
      }
      EXPECT_EQ(found, expected) << "for " << app;
      // undo the changes to the E-graph before it is destroyed
      trail.reset();
    }
    egraph->~EGraph();
  }

  /** The number of variables of a pattern, see checkTree. */
  static uint32_t numVars(const std::vector<uint32_t>& pattern)
  {
    return *std::max_element(pattern.begin(), pattern.end()) + 1;
  }

  TypeNode d_int;
  Node d_f;
};

TEST_F(TestTheoryWhiteQuantifiersEagerMam, insert_shared_compare)
{
  // f(X, X, X, X) shares both comparisons of f(X, X, Y, Y), and still has to
  // compare the first argument with the third
  checkTree({{0, 0, 1, 1}, {0, 0, 0, 0}});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, insert_shared_compare_reordered)
{
  // f(X, Y, Z, Z) moves the comparison of the last two arguments above that of
  // the first two, so the last pattern shares it first. It then has to share
  // the comparison of the first argument with the third too.
  checkTree({{0, 0, 1, 1}, {0, 0, 0, 0}, {0, 1, 2, 2}, {0, 0, 0, 0}});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, is_cgr_commutative)
{
  // the arguments of a commutative application may be in either order
  checkIsCgr(Kind::ADD, {0, 1}, {{0, 1}, {1, 0}});
  checkIsCgr(Kind::ADD, {0, 0}, {{0, 0}});
  checkIsCgr(Kind::SUB, {0, 1}, {{0, 1}});
}

TEST_F(TestTheoryWhiteQuantifiersEagerMam, can_compile)
{
  QuantifierNormalizer qn(d_nodeManager.get());
  Node x = qn.mkVar(0, d_int);
  Node y = qn.mkVar(1, d_int);
  Node q =
      d_nodeManager->mkNode(Kind::FORALL,
                            d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, x, y),
                            x.eqNode(y));
  auto canCompile = [&](std::vector<Node> args, size_t numArgs) {
    args.resize(numArgs, x);
    Node p = d_nodeManager->mkNode(Kind::ADD, args);
    return MamImpl::canCompile(q, d_nodeManager->mkNode(Kind::INST_PATTERN, p));
  };
  // the instructions have 16 bits for the number of arguments
  EXPECT_TRUE(canCompile({x, y}, 65535));
  EXPECT_FALSE(canCompile({x, y}, 65536));
  // y is not bound
  EXPECT_FALSE(canCompile({x}, 2));
}

}  // namespace test
}  // namespace cvc5::internal
