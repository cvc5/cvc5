/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for the utilities of the eager E-matching core.
 */

#include <memory>
#include <vector>

#include "expr/node.h"
#include "expr/node_algorithm.h"
#include "proof/eager_proof_generator.h"
#include "proof/proof_node.h"
#include "proof/trust_id.h"
#include "proof/trust_node.h"
#include "smt/env.h"
#include "test_smt.h"
#include "theory/quantifiers/eager/cg_table.h"
#include "theory/quantifiers/eager/enode.h"
#include "theory/quantifiers/eager/fingerprints.h"
#include "theory/quantifiers/eager/lemma_proof_generator.h"
#include "theory/quantifiers/eager/quantifier_normalizer.h"
#include "theory/quantifiers/eager/trail.h"
#include "util/rational.h"

namespace cvc5::internal {

using namespace theory::quantifiers::eager;

namespace test {

/**
 * Makes enodes in the scopes of a trail stack, which destroys them when their
 * scope is popped.
 */
class ENodeMaker
{
 public:
  /** Destroy the enodes while their terms are still alive. */
  ~ENodeMaker() { d_trail.reset(); }

  /** Make the enode of n, whose arguments must have one unless suppressed. */
  ENode* mk(const Node& n, bool suppressArgs = false)
  {
    ENode* e = ENode::mk(
        d_trail, d_app2enode, n, 0, suppressArgs, false, 0, !suppressArgs);
    if (d_app2enode.size() <= n.getId())
    {
      d_app2enode.resize(n.getId() + 1, nullptr);
    }
    d_app2enode[n.getId()] = e;
    d_terms.push_back(n);
    return e;
  }

  /** Push a scope. */
  void push()
  {
    d_trail.pushScope();
    d_scopes.push_back(d_terms.size());
  }

  /** Pop the newest scope, destroying the enodes made in it. */
  void pop()
  {
    d_trail.popScope(1);
    for (size_t i = d_scopes.back(), n = d_terms.size(); i < n; ++i)
    {
      d_app2enode[d_terms[i].getId()] = nullptr;
    }
    d_terms.resize(d_scopes.back());
    d_scopes.pop_back();
  }

  /** The stack that owns the memory of the enodes. */
  TrailStack d_trail;

 private:
  /** The enode of each term, by the id of the term. */
  App2ENode d_app2enode;
  /** The terms of the enodes, oldest first, which the enodes do not own. */
  std::vector<Node> d_terms;
  /** The size of d_terms when each scope was pushed. */
  std::vector<size_t> d_scopes;
};

class TestTheoryWhiteQuantifiersEager : public TestSmtNoFinishInit
{
 protected:
  void SetUp() override
  {
    TestSmtNoFinishInit::SetUp();
    d_slvEngine->setOption("produce-proofs", "true");
    d_slvEngine->setOption("proof-check", "eager");
    d_slvEngine->finishInit();

    d_int = d_nodeManager->integerType();
    d_bool = d_nodeManager->booleanType();
    d_false = d_nodeManager->mkConst(false);
    d_zero = d_nodeManager->mkConstInt(Rational(0));
    d_a = d_nodeManager->mkVar("a", d_bool);
    d_b = d_nodeManager->mkVar("b", d_bool);
    d_d = d_nodeManager->mkVar("d", d_bool);
    d_p =
        d_nodeManager->mkVar("P", d_nodeManager->mkFunctionType(d_int, d_bool));
    d_f = d_nodeManager->mkVar(
        "f", d_nodeManager->mkFunctionType({d_int, d_int}, d_int));
  }

  /** The closure of kind k with the single variable v and the given body. */
  Node mkClosure(Kind k, const Node& v, const Node& body)
  {
    return d_nodeManager->mkNode(
        k, d_nodeManager->mkNode(Kind::BOUND_VAR_LIST, v), body);
  }

  /** Check that pg gives a closed proof of f. */
  void checkProof(LemmaProofGenerator& pg, const Node& f)
  {
    ASSERT_TRUE(pg.hasProofFor(f));
    std::shared_ptr<ProofNode> pf = pg.getProofFor(f);
    ASSERT_NE(pf, nullptr);
    ASSERT_EQ(pf->getResult(), f);
    ASSERT_TRUE(pf->isClosed());
  }

  /**
   * Check the proof of the lemma form weakened by the negation of d, where
   * form is its own preprocessed form.
   */
  void checkWeakened(const Node& form, const Node& d)
  {
    Env& env = d_slvEngine->getEnv();
    EagerProofGenerator epg(env);
    LemmaProofGenerator pg(env);
    TrustNode trn = epg.mkTrustNodeTrusted(form, TrustId::THEORY_LEMMA, {}, {});
    pg.notifyPreprocessed(form, form, trn, TrustNode::null());
    Node w = pg.mkWeakened(form, d);
    ASSERT_FALSE(w.isNull());
    checkProof(pg, w);
  }

  TypeNode d_int;
  TypeNode d_bool;
  Node d_false;
  Node d_zero;
  Node d_a;
  Node d_b;
  Node d_d;
  Node d_p;
  Node d_f;
};

TEST_F(TestTheoryWhiteQuantifiersEager, instance_proof)
{
  LemmaProofGenerator pg(d_slvEngine->getEnv());
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node px = d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x);
  Node q = mkClosure(Kind::FORALL, x, px);
  Node lem = pg.mkInstance(q, {d_zero});
  ASSERT_EQ(lem,
            d_nodeManager->mkNode(
                Kind::IMPLIES,
                q,
                d_nodeManager->mkNode(Kind::APPLY_UF, d_p, d_zero)));
  checkProof(pg, lem);
}

TEST_F(TestTheoryWhiteQuantifiersEager, instance_proof_false_body)
{
  // SCOPE concludes (not q) instead of (=> q false)
  LemmaProofGenerator pg(d_slvEngine->getEnv());
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q = mkClosure(Kind::FORALL, x, d_false);
  Node lem = pg.mkInstance(q, {d_zero});
  ASSERT_EQ(lem, d_nodeManager->mkNode(Kind::IMPLIES, q, d_false));
  checkProof(pg, lem);
}

TEST_F(TestTheoryWhiteQuantifiersEager, instance_user_context)
{
  Env& env = d_slvEngine->getEnv();
  LemmaProofGenerator pg(env);
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x));
  env.getUserContext()->push();
  Node lem = pg.mkInstance(q, {d_zero});
  checkProof(pg, lem);
  // the instance is dropped with its user scope, and can be made again
  env.getUserContext()->pop();
  ASSERT_FALSE(pg.hasProofFor(lem));
  ASSERT_EQ(lem, pg.mkInstance(q, {d_zero}));
  checkProof(pg, lem);
}

TEST_F(TestTheoryWhiteQuantifiersEager, weakened_proof)
{
  Node ab = d_nodeManager->mkNode(Kind::OR, d_a, d_b);
  for (const Node& d : {d_d, d_d.notNode()})
  {
    checkWeakened(d_a, d);
    checkWeakened(ab, d);
  }
}

TEST_F(TestTheoryWhiteQuantifiersEager, weakened_proof_false)
{
  // SCOPE concludes (not d) instead of (=> d false)
  for (const Node& d : {d_d, d_d.notNode()})
  {
    checkWeakened(d_false, d);
  }
}

TEST_F(TestTheoryWhiteQuantifiersEager, weakened_proof_no_generator)
{
  // neither the lemma nor its preprocessing has a proof generator
  LemmaProofGenerator pg(d_slvEngine->getEnv());
  pg.notifyPreprocessed(
      d_a, d_a, TrustNode::mkTrustLemma(d_a), TrustNode::null());
  checkProof(pg, pg.mkWeakened(d_a, d_d));
  Node ab = d_nodeManager->mkNode(Kind::AND, d_a, d_b);
  pg.notifyPreprocessed(d_b,
                        d_b,
                        TrustNode::mkTrustLemma(ab),
                        TrustNode::mkTrustRewrite(ab, d_b));
  checkProof(pg, pg.mkWeakened(d_b, d_d));
}

TEST_F(TestTheoryWhiteQuantifiersEager, normalize_alpha_equivalent)
{
  QuantifierNormalizer qn(d_nodeManager.get());
  std::vector<Node> qs;
  for (const char* name : {"y", "z"})
  {
    Node x = d_nodeManager->mkBoundVar("x", d_int);
    Node v = d_nodeManager->mkBoundVar(name, d_int);
    Node fvx = d_nodeManager->mkNode(Kind::APPLY_UF, d_f, v, x);
    Node body = d_nodeManager->mkNode(Kind::APPLY_UF, d_p, fvx);
    qs.push_back(mkClosure(Kind::FORALL, x, mkClosure(Kind::EXISTS, v, body)));
  }
  ASSERT_NE(qs[0], qs[1]);
  Node n = qn.normalize(qs[0]);
  ASSERT_EQ(n, qn.normalize(qs[1]));
  ASSERT_EQ(n, qn.normalize(n));
  ASSERT_FALSE(expr::hasFreeVar(n));
}

TEST_F(TestTheoryWhiteQuantifiersEager, normalize_operator)
{
  // the bound variable g is an operator
  QuantifierNormalizer qn(d_nodeManager.get());
  TypeNode ii = d_nodeManager->mkFunctionType(d_int, d_int);
  Node g = d_nodeManager->mkBoundVar("g", ii);
  Node g0 = d_nodeManager->mkNode(Kind::APPLY_UF, g, d_zero);
  Node q = mkClosure(
      Kind::FORALL, g, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, g0));
  Node ev = qn.mkVar(0, ii);
  Node ev0 = d_nodeManager->mkNode(Kind::APPLY_UF, ev, d_zero);
  Node expected = mkClosure(
      Kind::FORALL, ev, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, ev0));
  ASSERT_EQ(expected, qn.normalize(q));
  ASSERT_FALSE(expr::hasFreeVar(qn.normalize(q)));
}

TEST_F(TestTheoryWhiteQuantifiersEager, normalize_other_binder)
{
  // the variables of binders other than quantifiers keep their names, while
  // those of the enclosing quantifiers are renamed under them
  QuantifierNormalizer qn(d_nodeManager.get());
  Node p = d_nodeManager->mkVar(
      "Q",
      d_nodeManager->mkFunctionType(d_nodeManager->mkFunctionType(d_int, d_int),
                                    d_bool));
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node y = d_nodeManager->mkBoundVar("y", d_int);
  Node ev = qn.mkVar(0, d_int);
  Node lam = mkClosure(
      Kind::LAMBDA, y, d_nodeManager->mkNode(Kind::APPLY_UF, d_f, y, x));
  Node lamEv = mkClosure(
      Kind::LAMBDA, y, d_nodeManager->mkNode(Kind::APPLY_UF, d_f, y, ev));
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, p, lam));
  Node expected = mkClosure(
      Kind::FORALL, ev, d_nodeManager->mkNode(Kind::APPLY_UF, p, lamEv));
  ASSERT_EQ(expected, qn.normalize(q));
}

TEST_F(TestTheoryWhiteQuantifiersEager, approx_set)
{
  ApproxSet s(3);
  s.insert(63);
  // 67 is mapped to the same bit as 3
  s.insert(67);
  ASSERT_EQ(s.size(), 2);
  ASSERT_TRUE(s.mayContain(3));
  ASSERT_FALSE(s.mayContain(4));
  std::vector<uint32_t> elems;
  for (uint32_t e : s)
  {
    elems.push_back(e);
  }
  ASSERT_EQ(elems, std::vector<uint32_t>({3, 63}));
  ASSERT_TRUE(s.emptyIntersection(ApproxSet(4)));
  ASSERT_TRUE(s.emptyIntersection(ApproxSet()));
  ASSERT_FALSE(s.emptyIntersection(ApproxSet(63)));
}

TEST_F(TestTheoryWhiteQuantifiersEager, enode_mk)
{
  Node x = d_nodeManager->mkVar("x", d_int);
  Node y = d_nodeManager->mkVar("y", d_int);
  Node fxy = d_nodeManager->mkNode(Kind::APPLY_UF, d_f, x, y);
  Node eq = d_nodeManager->mkNode(Kind::EQUAL, x, y);
  ENodeMaker em;
  ENode* ex = em.mk(x);
  ENode* ey = em.mk(y);
  // a leaf is its own declaration
  ASSERT_EQ(ex->getDecl(), x);
  ASSERT_EQ(ex->getNumArgs(), 0);
  em.push();
  ENode* ef = em.mk(fxy);
  ASSERT_EQ(ef->getDecl(), d_f);
  ASSERT_EQ(ef->getNumArgs(), 2);
  ASSERT_EQ(ef->getArg(0), ex);
  ASSERT_EQ(ef->getArg(1), ey);
  ASSERT_FALSE(ef->isCommutative());
  ASSERT_TRUE(ef->usesCgTable());
  em.push();
  ENode* ee = em.mk(eq);
  ASSERT_TRUE(ee->isEq() && ee->isBool() && ee->isCommutative());
  ASSERT_FALSE(ee->isTrueEq());
  ASSERT_EQ(ex->getParents(), ENodeVector({ef, ee}));
  // popping the scope of an enode removes it from the parents of its
  // arguments
  em.pop();
  ASSERT_EQ(ex->getParents(), ENodeVector({ef}));
  em.pop();
  ASSERT_EQ(ey->getNumParents(), 0);
  // suppressed arguments are not recorded
  ef = em.mk(fxy, true);
  ASSERT_EQ(ef->getNumArgs(), 0);
  ASSERT_FALSE(ef->usesCgTable());
  ASSERT_EQ(ex->getNumParents(), 0);
  // an equality without arguments is not a true equality
  ee = em.mk(eq, true);
  ASSERT_TRUE(ee->isEq());
  ASSERT_EQ(ee->getNumArgs(), 0);
  ASSERT_FALSE(ee->isTrueEq());
  ASSERT_FALSE(ee->usesCgTable());
}

TEST_F(TestTheoryWhiteQuantifiersEager, enode_pop)
{
  Node x = d_nodeManager->mkVar("x", d_int);
  Node y = d_nodeManager->mkVar("y", d_int);
  Node fxx = d_nodeManager->mkNode(Kind::APPLY_UF, d_f, x, x);
  Node ffxx = d_nodeManager->mkNode(Kind::APPLY_UF, d_f, fxx, fxx);
  ENodeMaker em;
  ENode* ex = em.mk(x);
  em.push();
  ENode* efxx = em.mk(fxx);
  ENode* effxx = em.mk(ffxx);
  ASSERT_EQ(ex->getParents(), ENodeVector({efxx, efxx}));
  ASSERT_EQ(efxx->getParents(), ENodeVector({effxx, effxx}));
  // popping the scope destroys the enodes made in it, newest first
  em.pop();
  ASSERT_EQ(ex->getNumParents(), 0);
  // the parents of x do not refer to enodes that reuse the released memory
  ENode* ey = em.mk(y);
  ASSERT_EQ(ex->getNumParents(), 0);
  ASSERT_EQ(ey->getNumParents(), 0);
}

TEST_F(TestTheoryWhiteQuantifiersEager, enode_congruent)
{
  Node x = d_nodeManager->mkVar("x", d_int);
  Node y = d_nodeManager->mkVar("y", d_int);
  ENodeMaker em;
  ENode* ex = em.mk(x);
  ENode* ey = em.mk(y);
  ENode* fxy = em.mk(d_nodeManager->mkNode(Kind::APPLY_UF, d_f, x, y));
  ENode* fyx = em.mk(d_nodeManager->mkNode(Kind::APPLY_UF, d_f, y, x));
  ENode* xy = em.mk(d_nodeManager->mkNode(Kind::ADD, x, y));
  ENode* yx = em.mk(d_nodeManager->mkNode(Kind::ADD, y, x));
  ENode* eq = em.mk(d_nodeManager->mkNode(Kind::EQUAL, x, y));
  ASSERT_FALSE(congruent(ex, ey));
  ASSERT_FALSE(congruent(fxy, fyx));
  ASSERT_FALSE(congruent(fxy, xy));
  ASSERT_TRUE(congruent(xy, yx));
  // congruence is modulo the classes of the arguments
  ey->d_root = ex;
  ASSERT_TRUE(congruent(fxy, fyx));
  ASSERT_TRUE(eq->isTrueEq());
  ASSERT_FALSE(eq->usesCgTable());
  ey->d_root = ey;
}

TEST_F(TestTheoryWhiteQuantifiersEager, tmp_enode)
{
  Node x = d_nodeManager->mkVar("x", d_int);
  Node y = d_nodeManager->mkVar("y", d_int);
  Node sum = d_nodeManager->mkNode(Kind::ADD, {x, y, x, y, x, y, x, y});
  ENodeMaker em;
  ENode* ex = em.mk(x);
  ENode* ey = em.mk(y);
  ENode* fxy = em.mk(d_nodeManager->mkNode(Kind::APPLY_UF, d_f, x, y));
  ENode* xy = em.mk(d_nodeManager->mkNode(Kind::ADD, x, y));
  ENode* esum = em.mk(sum);
  ENodeVector args{ex, ey, ex, ey, ex, ey, ex, ey};
  ENodeVector swapped{ey, ex};
  TmpENode tmp;
  ASSERT_TRUE(congruentApps(tmp.set(d_f, false, 2, args.data()), fxy));
  ASSERT_FALSE(congruentApps(tmp.set(d_f, false, 2, swapped.data()), fxy));
  TNode add = getDecl(sum);
  ASSERT_TRUE(congruentApps(tmp.set(add, true, 2, swapped.data()), xy));
  // more arguments than there is initially room for
  ASSERT_TRUE(congruentApps(tmp.set(add, true, 8, args.data()), esum));
  ASSERT_FALSE(congruentApps(tmp.set(add, true, 7, args.data()), esum));
  // the temporary enode is not a parent of its arguments
  ASSERT_EQ(ex->getParents(), ENodeVector({fxy, xy, esum, esum, esum, esum}));
}

TEST_F(TestTheoryWhiteQuantifiersEager, enode_lbl_hash)
{
  Node x = d_nodeManager->mkVar("x", d_int);
  Node y = d_nodeManager->mkVar("y", d_int);
  ENodeMaker em;
  ENode* ex = em.mk(x);
  ENode* ey = em.mk(y);
  ey->d_root = ex;
  em.d_trail.pushScope();
  ey->setLblHash(em.d_trail);
  ASSERT_TRUE(ey->hasLblHash());
  ASSERT_FALSE(ex->hasLblHash());
  // the label is added to the root of the class only
  ASSERT_TRUE(ex->getLbls().mayContain(ey->getLblHash()));
  ASSERT_TRUE(ey->getLbls().empty());
  em.d_trail.popScope(1);
  ASSERT_FALSE(ey->hasLblHash());
  ASSERT_TRUE(ex->getLbls().empty());
  ey->d_root = ey;
}

TEST_F(TestTheoryWhiteQuantifiersEager, cg_table)
{
  Node x = d_nodeManager->mkVar("x", d_int);
  Node y = d_nodeManager->mkVar("y", d_int);
  ENodeMaker em;
  em.mk(x);
  em.mk(y);
  ENode* fxy = em.mk(d_nodeManager->mkNode(Kind::APPLY_UF, d_f, x, y));
  ENode* fyx = em.mk(d_nodeManager->mkNode(Kind::APPLY_UF, d_f, y, x));
  ENode* xy = em.mk(d_nodeManager->mkNode(Kind::ADD, x, y));
  ENode* yx = em.mk(d_nodeManager->mkNode(Kind::ADD, y, x));

  CgTable table;
  ASSERT_EQ(table.insert(fxy), fxy);
  ASSERT_EQ(table.find(fyx), nullptr);
  ASSERT_EQ(table.insert(fyx), fyx);
  ASSERT_EQ(table.insert(xy), xy);
  ASSERT_EQ(table.find(yx), xy);
  ASSERT_EQ(table.insert(yx), xy);
  ASSERT_TRUE(table.containsPtr(xy));
  ASSERT_FALSE(table.containsPtr(yx));
  table.erase(xy);
  ASSERT_EQ(table.find(yx), nullptr);
  ASSERT_EQ(table.insert(yx), yx);
  ASSERT_EQ(table.find(xy), yx);
#ifdef CVC5_ASSERTIONS
  // only the element itself can be erased, not one congruent to it
  ASSERT_DEATH(table.erase(xy), "containsPtr\\(n\\)");
#endif
}

TEST_F(TestTheoryWhiteQuantifiersEager, fingerprints)
{
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x));
  Node r = mkClosure(Kind::FORALL, x, d_false);
  Node a = d_nodeManager->mkVar("a", d_int);
  ENodeMaker em;
  ENode* zero = em.mk(d_zero);
  ENode* ea = em.mk(a);
  ENode* args[] = {zero};
  ENode* otherArgs[] = {ea};
  FingerprintSet set(em.d_trail);

  ASSERT_NE(set.insert(q, 1, args), nullptr);
  ASSERT_EQ(set.insert(q, 1, args), nullptr);
  ASSERT_NE(set.insert(r, 1, args), nullptr);

  em.push();
  Fingerprint* f = set.insert(q, 1, otherArgs);
  ASSERT_NE(f, nullptr);
  ASSERT_EQ(f->getQuantifier(), q);
  ASSERT_EQ(f->getNumArgs(), 1);
  ASSERT_EQ(f->getArg(0), ea);
  ASSERT_EQ(set.insert(q, 1, otherArgs), nullptr);
  em.pop();

  ASSERT_EQ(set.insert(q, 1, args), nullptr);
  f = set.insert(q, 1, otherArgs);
  ASSERT_NE(f, nullptr);
  ASSERT_EQ(f->getArg(0), ea);

  // a quantifier without bindings
  ASSERT_NE(set.insert(q, 0, nullptr), nullptr);
  ASSERT_EQ(set.insert(q, 0, nullptr), nullptr);
}

TEST_F(TestTheoryWhiteQuantifiersEager, fingerprints_modulo_classes)
{
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x));
  Node a = d_nodeManager->mkVar("a", d_int);
  Node b = d_nodeManager->mkVar("b", d_int);
  Node c = d_nodeManager->mkVar("c", d_int);
  ENodeMaker em;
  ENode* ea = em.mk(a);
  ENode* eb = em.mk(b);
  ENode* ec = em.mk(c);
  ENode* aArgs[] = {ea};
  ENode* bArgs[] = {eb};
  ENode* cArgs[] = {ec};
  FingerprintSet set(em.d_trail);

  // the checks made while a root is changed do not return, so that it is
  // restored before the enodes are destroyed
  ASSERT_NE(set.insert(q, 1, aArgs), nullptr);
  // b is merged into a after the instance for a was recorded
  eb->d_root = ea;
  EXPECT_EQ(set.insert(q, 1, bArgs), nullptr);
  eb->d_root = eb;
  // the bindings are recorded as the roots of their classes
  ec->d_root = eb;
  Fingerprint* f = set.insert(q, 1, cArgs);
  EXPECT_NE(f, nullptr);
  EXPECT_EQ(f == nullptr ? nullptr : f->getArg(0), eb);
  ec->d_root = ec;
  ASSERT_EQ(set.insert(q, 1, bArgs), nullptr);
}

TEST_F(TestTheoryWhiteQuantifiersEager, fingerprints_large)
{
  // more bindings than fit in one allocation of the context memory manager,
  // which are popped after a fingerprint whose bindings do fit
  Node x = d_nodeManager->mkBoundVar("x", d_int);
  Node q =
      mkClosure(Kind::FORALL, x, d_nodeManager->mkNode(Kind::APPLY_UF, d_p, x));
  ENodeMaker em;
  ENode* zero = em.mk(d_zero);
  size_t n =
      context::ContextMemoryManager::getMaxAllocationSize() / sizeof(ENode*)
      + 1;
  ENodeVector args(n, zero);
  FingerprintSet set(em.d_trail);
  em.push();
  ASSERT_NE(set.insert(q, 1, args.data()), nullptr);
  ASSERT_NE(set.insert(q, n, args.data()), nullptr);
  ASSERT_EQ(set.insert(q, n, args.data()), nullptr);
  em.pop();
  ASSERT_NE(set.insert(q, n, args.data()), nullptr);
  ASSERT_NE(set.insert(q, 1, args.data()), nullptr);
}

}  // namespace test
}  // namespace cvc5::internal
