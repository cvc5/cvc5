/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Solver for bag.fold, and for the sums bag.card and bag.map reduce to.
 */

#include "theory/bags/fold_solver.h"

#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/emptybag.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "options/bags_options.h"
#include "options/options.h"
#include "theory/bags/inference_manager.h"
#include "theory/bags/solver_state.h"
#include "theory/datatypes/project_op.h"
#include "theory/datatypes/tuple_utils.h"
#include "theory/smt_engine_subsolver.h"
#include "theory/theory_model.h"
#include "theory/uf/equality_engine.h"
#include "theory/uf/equality_engine_iterator.h"
#include "theory/uf/function_const.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace bags {

namespace {
/** Lemmas of kind (1) are not chained deeper than this. */
const uint32_t s_maxDepth = 24;
/** A fold over (bag x c) is written out for constants c up to this. */
const uint32_t s_maxUnfold = 32;
/** The number of steps to evaluate a fold on a bag of the model. */
const uint32_t s_maxEvalSteps = 4096;
/** The number of known elements that suggest coefficients of a combination. */
const size_t s_maxDirections = 8;
/**
 * The number of multiplicities of an element for which a sum is stated
 * linearly, before the product of weight and multiplicity is used.
 */
const size_t s_maxFixedCounts = 3;
/** The number of step lemmas of one last call, per fold. */
const size_t s_maxStepLemmas = 4;
/** The number of known elements tried for one sum in one last call. */
const size_t s_maxReuse = 4;
/**
 * Two sums are related if their weights have parameters in common. The
 * subterms of the terms equal to a parameter count too, up to this depth.
 */
const size_t s_maxSignatureDepth = 3;
/** The time limit, in milliseconds, of a subsolver that classifies a step. */
const unsigned long s_subsolverTimeout = 2000;
}  // namespace

FoldSolver::FoldSolver(Env& env, SolverState& s, InferenceManager& im)
    : EnvObj(env),
      d_state(s),
      d_im(im),
      d_foldSkolems(userContext()),
      d_sent(userContext()),
      d_incomplete(false),
      d_reused(false)
{
  NodeManager* nm = nodeManager();
  d_zero = nm->mkConstInt(Rational(0));
  d_one = nm->mkConstInt(Rational(1));
  d_true = nm->mkConst(true);
}

FoldSolver::~FoldSolver() {}

void FoldSolver::reset()
{
  d_mapCounts.clear();
  d_active.clear();
  d_activeIndex.clear();
  d_distributed.clear();
  d_parts.clear();
}

Node FoldSolver::registerFold(Node n, Node term)
{
  Assert(n.getKind() == Kind::BAG_FOLD);
  // The skolem stands for term, if given. For (bag.card A) this is the
  // bag.card term, not the fold n that it is reduced to.
  Node k = SkolemManager::mkPurifySkolem(term.isNull() ? n : term);
  if (d_foldTerm.find(k) == d_foldTerm.end())
  {
    d_foldTerm[k] = n;
  }
  bool found = false;
  for (const Node& s : d_foldSkolems)
  {
    found = found || s == k;
  }
  if (!found)
  {
    d_foldSkolems.push_back(k);
  }
  return k;
}

Node FoldSolver::purify(const Node& t)
{
  if (t.isClosure() || t.getNumChildren() == 0)
  {
    return t;
  }
  std::unordered_map<Node, Node>::iterator it = d_purified.find(t);
  if (it != d_purified.end())
  {
    return it->second;
  }
  std::vector<Node> children;
  if (t.getMetaKind() == metakind::PARAMETERIZED)
  {
    children.push_back(t.getOperator());
  }
  bool changed = false;
  for (const Node& c : t)
  {
    children.push_back(purify(c));
    changed = changed || children.back() != c;
  }
  Node ret = changed ? nodeManager()->mkNode(t.getKind(), children) : t;
  if (ret.getKind() == Kind::BAG_FOLD)
  {
    ret = registerFold(ret);
  }
  d_purified[t] = ret;
  return ret;
}

bool FoldSolver::needsCheckLastEffort() const { return !d_active.empty(); }

//------------------------------------------------------------ functions

Node FoldSolver::getElementVar(const TypeNode& tn)
{
  std::map<TypeNode, Node>::iterator it = d_elementVars.find(tn);
  if (it != d_elementVars.end())
  {
    return it->second;
  }
  Node x = NodeManager::mkBoundVar("x", tn);
  d_elementVars[tn] = x;
  return x;
}

Node FoldSolver::getSecondElementVar(const TypeNode& tn)
{
  std::map<TypeNode, Node>::iterator it = d_secondElementVars.find(tn);
  if (it != d_secondElementVars.end())
  {
    return it->second;
  }
  Node y = NodeManager::mkBoundVar("y", tn);
  d_secondElementVars[tn] = y;
  return y;
}

Node FoldSolver::getAccVar(const TypeNode& tn)
{
  std::map<TypeNode, Node>::iterator it = d_accVars.find(tn);
  if (it != d_accVars.end())
  {
    return it->second;
  }
  Node r = NodeManager::mkBoundVar("r", tn);
  d_accVars[tn] = r;
  return r;
}

Node FoldSolver::getSecondAccVar(const TypeNode& tn)
{
  std::map<TypeNode, Node>::iterator it = d_secondAccVars.find(tn);
  if (it != d_secondAccVars.end())
  {
    return it->second;
  }
  Node a = NodeManager::mkBoundVar("a", tn);
  d_secondAccVars[tn] = a;
  return a;
}

Node FoldSolver::apply(const Node& f, const Node& x)
{
  // the rewriter beta-reduces without capturing variables
  return rewrite(nodeManager()->mkNode(Kind::APPLY_UF, f, x));
}

Node FoldSolver::apply(const Node& f, const Node& x, const Node& r)
{
  return rewrite(nodeManager()->mkNode(Kind::APPLY_UF, f, x, r));
}

Node FoldSolver::mkWeight(const TypeNode& elementType, const Node& body)
{
  NodeManager* nm = nodeManager();
  Node x = getElementVar(elementType);
  return nm->mkNode(Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, x), body);
}

Node FoldSolver::mkStep(const TypeNode& elementType,
                        const TypeNode& accType,
                        const Node& body)
{
  NodeManager* nm = nodeManager();
  Node x = getElementVar(elementType);
  Node r = getAccVar(accType);
  return nm->mkNode(Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, x, r), body);
}

Node FoldSolver::getWeightOfStep(const Node& f)
{
  std::unordered_map<Node, Node>::iterator it = d_stepWeight.find(f);
  if (it != d_stepWeight.end())
  {
    return it->second;
  }
  Node ret;
  TypeNode ft = f.getType();
  std::vector<TypeNode> args = ft.getArgTypes();
  TypeNode accType = ft.getRangeType();
  if (args.size() == 2 && accType.isRealOrInt())
  {
    NodeManager* nm = nodeManager();
    Node x = getElementVar(args[0]);
    Node r = getAccVar(accType);
    // (f x r) - r is the weight of x if it does not mention r
    Node diff = rewrite(nm->mkNode(Kind::SUB, apply(f, x, r), r));
    if (!expr::hasSubterm(diff, r))
    {
      ret = mkWeight(args[0], diff);
    }
  }
  d_stepWeight[f] = ret;
  return ret;
}

bool FoldSolver::isNonNegative(const Node& w)
{
  std::unordered_map<Node, bool>::iterator it = d_nonNegative.find(w);
  if (it != d_nonNegative.end())
  {
    return it->second;
  }
  bool ret = false;
  Node body = w.getKind() == Kind::LAMBDA ? w[1] : w;
  switch (body.getKind())
  {
    case Kind::CONST_INTEGER:
    case Kind::CONST_RATIONAL:
      ret = body.getConst<Rational>().sgn() >= 0;
      break;
    case Kind::ITE:
      ret = isNonNegative(body[1]) && isNonNegative(body[2]);
      break;
    case Kind::ADD:
    case Kind::MULT:
    case Kind::NONLINEAR_MULT:
    {
      ret = true;
      for (const Node& c : body)
      {
        ret = ret && isNonNegative(c);
      }
      break;
    }
    case Kind::TO_REAL: ret = isNonNegative(body[0]); break;
    case Kind::BAG_FOLD:
    {
      // a sum of weights that are not negative, as nestProduct builds:
      // (bag.fold (lambda ((y E) (r Int)) (+ r (w y))) 0 B)
      const Node& step = body[0];
      if (step.getKind() == Kind::LAMBDA && step[0].getNumChildren() == 2
          && step[1].getKind() == Kind::ADD)
      {
        Node r = step[0][1];
        size_t numAcc = 0;
        ret = isNonNegative(body[1]);
        for (const Node& c : step[1])
        {
          if (c == r)
          {
            numAcc++;
          }
          else
          {
            ret = ret && !expr::hasSubterm(c, r) && isNonNegative(c);
          }
        }
        ret = ret && numAcc == 1;
      }
      break;
    }
    default: break;
  }
  d_nonNegative[w] = ret;
  return ret;
}

//------------------------------------------------------------ folds

Node FoldSolver::mkSum(const Node& w, const Node& bag, uint32_t depth)
{
  Assert(w.getKind() == Kind::LAMBDA && w[0].getNumChildren() == 1);
  Assert(w[0][0] == getElementVar(bag.getType().getBagElementType()));
  // The skolem is not the purification of a bag.fold term: the rewriter
  // would write such a term out for a bag such as (bag e 1000000).
  SkolemManager* sm = nodeManager()->getSkolemManager();
  Node k = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_SUM, {w, bag});
  if (d_aggInfo.find(k) == d_aggInfo.end())
  {
    Agg a;
    a.d_val = k;
    a.d_bag = bag;
    a.d_isSum = true;
    a.d_fun = w;
    a.d_depth = depth;
    d_aggInfo[k] = a;
    Trace("bags-fold") << "FoldSolver: sum " << k << " := sum(" << w << ", "
                       << bag << ")" << std::endl;
  }
  return k;
}

Node FoldSolver::mkFold(const Node& f,
                        const Node& init,
                        const Node& bag,
                        uint32_t depth)
{
  NodeManager* nm = nodeManager();
  Node fold = nm->mkNode(Kind::BAG_FOLD, f, init, bag);
  Node k = SkolemManager::mkPurifySkolem(fold);
  if (d_aggInfo.find(k) == d_aggInfo.end())
  {
    Agg a;
    a.d_val = k;
    a.d_bag = bag;
    a.d_isSum = false;
    a.d_fun = f;
    a.d_init = init;
    a.d_depth = depth;
    d_aggInfo[k] = a;
    Trace("bags-fold") << "FoldSolver: fold " << k << " := " << fold
                       << std::endl;
  }
  return k;
}

Node FoldSolver::mkMapCount(Node n, Node y)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  NodeManager* nm = nodeManager();
  TypeNode elementType = n[1].getType().getBagElementType();
  Node x = getElementVar(elementType);
  Node inFiber = nm->mkNode(Kind::EQUAL, apply(n[0], x), y);
  Node body = rewrite(nm->mkNode(Kind::ITE, inFiber, d_one, d_zero));
  Node s = mkSum(mkWeight(elementType, body), n[1], 0);
  d_mapCounts.push_back(s);
  return s;
}

Node FoldSolver::liftIte(const Node& op, const Node& t)
{
  NodeManager* nm = nodeManager();
  if (t.getKind() == Kind::ITE)
  {
    return nm->mkNode(Kind::ITE, {t[0], liftIte(op, t[1]), liftIte(op, t[2])});
  }
  Kind k = op.getType().isDatatypeTester() ? Kind::APPLY_TESTER
                                           : Kind::APPLY_SELECTOR;
  return rewrite(nm->mkNode(k, op, t));
}

const std::vector<Node>& FoldSolver::getComponentsOfStep(const Node& f)
{
  std::unordered_map<Node, std::vector<Node>>::iterator it =
      d_stepComponents.find(f);
  if (it != d_stepComponents.end())
  {
    return it->second;
  }
  std::vector<Node>& ret = d_stepComponents[f];
  TypeNode accType = f[1].getType();
  if (!accType.isTuple())
  {
    return ret;
  }
  TypeNode elementType = f[0][0].getType();
  Node r = f[0][1];
  const DType& dt = accType.getDType();
  size_t n = accType.getTupleLength();
  std::vector<Node> steps;
  for (size_t i = 0; i < n; i++)
  {
    // the i-th component of the step may only read the i-th component of r
    Node sel = dt[0].getSelector(i);
    Node body = liftIte(sel, f[1]);
    Node ri = getAccVar(body.getType());
    Node own = datatypes::TupleUtils::nthElementOfTuple(r, i);
    body = body.substitute(TNode(own), TNode(ri));
    if (expr::hasSubterm(body, r))
    {
      return ret;
    }
    TypeNode componentType = ri.getType();
    Node componentBody = rewrite(body);
    steps.push_back(mkStep(elementType, componentType, componentBody));
  }
  ret = steps;
  return ret;
}

bool FoldSolver::isValid(const Node& formula)
{
  Node negation = rewrite(formula.notNode());
  if (negation.isConst())
  {
    return !negation.getConst<bool>();
  }
  Options subOptions;
  subOptions.copyValues(options());
  SubsolverSetupInfo ssi(d_env, subOptions);
  Result result = checkWithSubsolver(negation, ssi, true, s_subsolverTimeout);
  return result.getStatus() == Result::UNSAT;
}

const FoldSolver::NullableSum& FoldSolver::getNullableSumOfStep(const Node& f)
{
  std::unordered_map<Node, NullableSum>::iterator it = d_stepNullable.find(f);
  if (it != d_stepNullable.end())
  {
    return it->second;
  }
  NullableSum& ret = d_stepNullable[f];
  ret.d_isSum = false;
  ret.d_fromNull = false;
  TypeNode accType = f[1].getType();
  if (!accType.isNullable() || !accType.getNullableElementType().isRealOrInt())
  {
    return ret;
  }
  NodeManager* nm = nodeManager();
  TypeNode elementType = f[0][0].getType();
  TypeNode numType = accType.getNullableElementType();
  const DType& dt = accType.getDType();
  Node isSome = dt[1].getTester();
  Node val = dt[1][0].getSelector();
  Node some = dt[1].getConstructor();
  Node null = nm->mkNode(Kind::APPLY_CONSTRUCTOR, dt[0].getConstructor());
  Node zero = NodeManager::mkConstRealOrInt(numType, Rational(0));
  auto mkSome = [&](const Node& t) {
    return nm->mkNode(Kind::APPLY_CONSTRUCTOR, some, t);
  };
  // an element and a number, which the subsolver sees as constants
  Node e = NodeManager::mkDummySkolem("e", elementType);
  Node v = NodeManager::mkDummySkolem("v", numType);
  // what e adds to a value that is not null
  Node we = liftIte(val, apply(f, e, mkSome(zero)));
  // (f e (nullable.some v)) = (nullable.some (+ v (w e)))
  Node stepped = apply(f, e, mkSome(v));
  Node added = mkSome(nm->mkNode(Kind::ADD, v, we));
  Node onSome = stepped.eqNode(added);
  if (!isValid(onSome))
  {
    return ret;
  }
  ret.d_isSum = true;
  Node x = getElementVar(elementType);
  ret.d_weight = mkWeight(elementType, liftIte(val, apply(f, x, mkSome(zero))));
  // Starting from null: an element either leaves it null and adds nothing
  // later, or makes it the element's weight.
  Node fromNull = apply(f, e, null);
  Node starts = liftIte(isSome, fromNull);
  Node started = nm->mkNode(Kind::IMPLIES, starts, fromNull.eqNode(mkSome(we)));
  Node skipped = nm->mkNode(Kind::IMPLIES, {starts.notNode(), we.eqNode(zero)});
  if (isValid(nm->mkNode(Kind::AND, started, skipped)))
  {
    ret.d_fromNull = true;
    Node startsX = liftIte(isSome, apply(f, x, null));
    ret.d_starts = mkWeight(
        elementType, rewrite(nm->mkNode(Kind::ITE, startsX, d_one, d_zero)));
  }
  return ret;
}

const FoldSolver::Semilattice& FoldSolver::getSemilatticeOfStep(const Node& f)
{
  std::unordered_map<Node, Semilattice>::iterator it =
      d_stepSemilattice.find(f);
  if (it != d_stepSemilattice.end())
  {
    return it->second;
  }
  Semilattice& ret = d_stepSemilattice[f];
  ret.d_isSemilattice = false;
  NodeManager* nm = nodeManager();
  Node x = f[0][0];
  Node r = f[0][1];
  TypeNode accType = r.getType();
  // the largest subterms of the body that have the type of the accumulator,
  // depend on the element and not on the accumulator
  std::vector<Node> parts;
  std::unordered_set<Node> visited;
  std::vector<Node> visit;
  visit.push_back(f[1]);
  while (!visit.empty())
  {
    Node cur = visit.back();
    visit.pop_back();
    if (!visited.insert(cur).second || !expr::hasSubterm(cur, x))
    {
      continue;
    }
    if (!expr::hasSubterm(cur, r) && CVC5_EQUAL(cur.getType(), accType))
    {
      parts.push_back(cur);
      continue;
    }
    if (cur.isClosure())
    {
      return ret;
    }
    visit.insert(visit.end(), cur.begin(), cur.end());
  }
  if (parts.size() != 1)
  {
    return ret;
  }
  // (f x r) = (h (g x) r)
  Node a = getSecondAccVar(accType);
  Node body = f[1].substitute(TNode(parts[0]), TNode(a));
  if (expr::hasSubterm(body, x))
  {
    return ret;
  }
  Node h =
      nm->mkNode(Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, a, r), body);
  // h is commutative, associative and idempotent
  Node c1 = NodeManager::mkDummySkolem("a", accType);
  Node c2 = NodeManager::mkDummySkolem("b", accType);
  Node c3 = NodeManager::mkDummySkolem("c", accType);
  Node h12 = apply(h, c1, c2);
  Node h21 = apply(h, c2, c1);
  Node commutative = h12.eqNode(h21);
  Node h23 = apply(h, c2, c3);
  Node left = apply(h, c1, h23);
  Node right = apply(h, h12, c3);
  Node associative = left.eqNode(right);
  Node idempotent = apply(h, c1, c1).eqNode(c1);
  if (isValid(nm->mkNode(Kind::AND, commutative, associative, idempotent)))
  {
    ret.d_isSemilattice = true;
    ret.d_combine = h;
    ret.d_part = mkWeight(x.getType(), parts[0]);
  }
  return ret;
}

Node FoldSolver::mkSemilatticeFold(const Node& h,
                                   const Node& g,
                                   const Node& guard,
                                   const Node& init,
                                   const Node& bag,
                                   uint32_t depth)
{
  NodeManager* nm = nodeManager();
  TypeNode elementType = bag.getType().getBagElementType();
  TypeNode accType = init.getType();
  Node r = getAccVar(accType);
  // (lambda ((x E) (r T)) (ite (guard x) (h (g x) r) r))
  Node body = rewrite(nm->mkNode(Kind::ITE, guard[1], apply(h, g[1], r), r));
  Node k = mkFold(mkStep(elementType, accType, body), init, bag, depth);
  Agg& a = d_aggInfo[k];
  a.d_combine = h;
  a.d_part = g;
  a.d_guard = guard;
  return k;
}

Node FoldSolver::mkFoldValue(const Node& f,
                             const Node& init,
                             const Node& bag,
                             uint32_t depth)
{
  NodeManager* nm = nodeManager();
  // a sum
  Node w = getWeightOfStep(f);
  if (!w.isNull())
  {
    // (bag.fold (lambda ((x E) (r Int)) (+ r (w x))) t A) = t + sum(w, A)
    Node s = mkSum(w, bag, depth);
    activate(s);
    return nm->mkNode(Kind::ADD, init, s);
  }
  TypeNode accType = f[1].getType();
  // a tuple of folds
  const std::vector<Node>& components = getComponentsOfStep(f);
  if (!components.empty())
  {
    const DType& dt = accType.getDType();
    std::vector<Node> children;
    children.push_back(dt[0].getConstructor());
    for (size_t i = 0, n = components.size(); i < n; i++)
    {
      Node ti = liftIte(dt[0].getSelector(i), init);
      children.push_back(mkFoldValue(components[i], ti, bag, depth));
    }
    return nm->mkNode(Kind::APPLY_CONSTRUCTOR, children);
  }
  if (!expr::hasSubterm(f[1], f[0][0]) && !expr::hasSubterm(f[1], f[0][1]))
  {
    // a step that is a constant c: c if the bag has an element, else init
    TypeNode elementType = f[0][0].getType();
    Node s = mkSum(mkWeight(elementType, d_one), bag, depth);
    activate(s);
    return nm->mkNode(Kind::ITE, nm->mkNode(Kind::GEQ, s, d_one), f[1], init);
  }
  // a sum of numbers that may be null
  const NullableSum& ns = getNullableSumOfStep(f);
  if (ns.d_isSum)
  {
    const DType& dt = accType.getDType();
    Node isSome = rewrite(liftIte(dt[1].getTester(), init));
    Node null = nm->mkNode(Kind::APPLY_CONSTRUCTOR, dt[0].getConstructor());
    if (!isSome.isConst() || isSome.getConst<bool>())
    {
      Node s = mkSum(ns.d_weight, bag, depth);
      activate(s);
      Node some = dt[1].getConstructor();
      Node t = liftIte(dt[1][0].getSelector(), init);
      // from (nullable.some t): (nullable.some (+ t sum(w, A)))
      Node fromSome = nm->mkNode(
          Kind::APPLY_CONSTRUCTOR, some, nm->mkNode(Kind::ADD, t, s));
      if (isSome.isConst())
      {
        return fromSome;
      }
      Node fromNull;
      if (ns.d_fromNull)
      {
        // from null: null if no element starts the sum, else
        // (nullable.some sum(w, A))
        Node c = mkSum(ns.d_starts, bag, depth);
        activate(c);
        fromNull = nm->mkNode(Kind::ITE,
                              {c.eqNode(d_zero),
                               null,
                               nm->mkNode(Kind::APPLY_CONSTRUCTOR, some, s)});
      }
      else
      {
        // from null: a fold that is not a sum
        fromNull = mkFold(f, null, bag, depth);
        activate(fromNull);
      }
      return nm->mkNode(Kind::ITE, isSome, fromSome, fromNull);
    }
    if (ns.d_fromNull)
    {
      // the initial value is null
      Node s = mkSum(ns.d_weight, bag, depth);
      activate(s);
      Node c = mkSum(ns.d_starts, bag, depth);
      activate(c);
      return nm->mkNode(
          Kind::ITE,
          {c.eqNode(d_zero),
           null,
           nm->mkNode(Kind::APPLY_CONSTRUCTOR, dt[1].getConstructor(), s)});
    }
  }
  // a fold that combines the elements by an operation such as min or max
  const Semilattice& sl = getSemilatticeOfStep(f);
  if (sl.d_isSemilattice)
  {
    TypeNode elementType = f[0][0].getType();
    Node k = mkSemilatticeFold(sl.d_combine,
                               sl.d_part,
                               mkWeight(elementType, d_true),
                               init,
                               bag,
                               depth);
    activate(k);
    return k;
  }
  // any other fold
  Node k = mkFold(f, init, bag, depth);
  activate(k);
  return k;
}

Node FoldSolver::canonize(const Node& t, std::vector<Node>& eqs)
{
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  if (t.isConst() || t.getKind() == Kind::BOUND_VARIABLE
      || t.getKind() == Kind::BOUND_VAR_LIST)
  {
    return t;
  }
  if (ee->hasTerm(t) && !t.getType().isFunction())
  {
    Node r = ee->getRepresentative(t);
    if (r != t)
    {
      Node eq = t.eqNode(r);
      if (std::find(eqs.begin(), eqs.end(), eq) == eqs.end())
      {
        eqs.push_back(eq);
      }
    }
    return r;
  }
  if (t.getNumChildren() == 0)
  {
    return t;
  }
  std::vector<Node> children;
  if (t.getMetaKind() == metakind::PARAMETERIZED)
  {
    children.push_back(t.getOperator());
  }
  bool changed = false;
  for (const Node& c : t)
  {
    children.push_back(canonize(c, eqs));
    changed = changed || children.back() != c;
  }
  return changed ? nodeManager()->mkNode(t.getKind(), children) : t;
}

void FoldSolver::activate(const Node& val)
{
  if (d_activeIndex.find(val) != d_activeIndex.end())
  {
    return;
  }
  d_activeIndex[val] = d_active.size();
  d_active.push_back(val);
  d_distributed.push_back(false);
  d_parts.emplace_back();
}

void FoldSolver::setDistributed(size_t i, const std::vector<Node>& parts)
{
  d_distributed[i] = true;
  d_parts[i].push_back(parts);
  // the bags of the fold and of the folds above it are above its parts
  const Node& val = d_active[i];
  std::set<Node> above = d_above[val];
  above.insert(d_aggInfo[val].d_bag);
  for (const Node& p : parts)
  {
    d_above[p].insert(above.begin(), above.end());
  }
}

bool FoldSolver::isCyclic(size_t i, const Node& u)
{
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  auto repOf = [ee](const Node& t) {
    return ee->hasTerm(t) ? Node(ee->getRepresentative(t)) : t;
  };
  // the classes of the bags above the fold
  const Node& val = d_active[i];
  std::set<Node> reps;
  for (const Node& b : d_above[val])
  {
    reps.insert(repOf(b));
  }
  if (reps.empty())
  {
    return false;
  }
  // does a bag inside u belong to one of them?
  std::unordered_set<Node> visited;
  std::vector<Node> visit(u.begin(), u.end());
  while (!visit.empty())
  {
    Node cur = visit.back();
    visit.pop_back();
    if (cur.isClosure() || !visited.insert(cur).second)
    {
      continue;
    }
    if (cur.getType().isBag() && reps.find(repOf(cur)) != reps.end())
    {
      return true;
    }
    visit.insert(visit.end(), cur.begin(), cur.end());
  }
  return false;
}

bool FoldSolver::sendLemma(const Node& premise,
                           const Node& conclusion,
                           InferenceId id)
{
  Node lemma = premise.isNull()
                   ? conclusion
                   : nodeManager()->mkNode(Kind::IMPLIES, premise, conclusion);
  if (d_sent.find(lemma) != d_sent.end())
  {
    return false;
  }
  d_sent.insert(lemma);
  Trace("bags-fold-lemma") << "FoldSolver: " << id << " : " << lemma
                           << std::endl;
  Trace("bags-fold-round") << "  -> " << id << std::endl;
  return d_im.addPendingLemma(lemma, id);
}

void FoldSolver::checkFull() { computeActive(); }

void FoldSolver::computeActive()
{
  d_active.clear();
  d_activeIndex.clear();
  d_distributed.clear();
  d_parts.clear();
  d_congruent.clear();
  d_above.clear();
  if (TraceIsOn("bags-fold-state"))
  {
    size_t numElements = 0;
    for (const Node& bag : d_state.getBags())
    {
      numElements += d_state.getElementCountPairs(bag).size();
    }
    Trace("bags-fold-state")
        << "FoldSolver: full check, " << d_foldSkolems.size()
        << " registered folds, " << d_mapCounts.size() << " map counts, "
        << d_state.getBags().size() << " bags, " << numElements << " elements"
        << std::endl;
  }
  // the registered folds and their values, in the order of registration
  std::vector<Node> skolems;
  std::vector<Node> values;
  // Maps (SEXPR bag function init), after canonize, to the first registered
  // fold with these, its value, and the equalities canonize used for it.
  std::map<Node, std::pair<size_t, std::vector<Node>>> registered;
  NodeManager* nm = nodeManager();
  for (const Node& k : d_foldSkolems)
  {
    Node n = d_foldTerm[k];
    // Registered folds are equal if their bags, functions and initial values
    // are, once each term of the equality engine in them is replaced by the
    // representative of its class, as for the rows of one group written with
    // two terms for its key. Only the first of such folds gets a value.
    std::vector<Node> eqs;
    std::vector<Node> key;
    key.push_back(canonize(n[2], eqs));
    key.push_back(canonize(n[0], eqs));
    key.push_back(canonize(n[1], eqs));
    std::pair<std::map<Node, std::pair<size_t, std::vector<Node>>>::iterator,
              bool>
        ins = registered.emplace(nm->mkNode(Kind::SEXPR, key),
                                 std::make_pair(skolems.size(), eqs));
    if (!ins.second)
    {
      const std::pair<size_t, std::vector<Node>>& first = ins.first->second;
      eqs.insert(eqs.end(), first.second.begin(), first.second.end());
      Node premise = eqs.empty() ? Node::null() : nm->mkAnd(eqs);
      Node same = k.eqNode(skolems[first.first]);
      sendLemma(premise, same, InferenceId::BAGS_FOLD_CONG);
      skolems.push_back(k);
      values.push_back(values[first.first]);
      continue;
    }
    // the value of the fold, in terms of sums and of simpler folds
    TypeNode ft = n[0].getType();
    TypeNode elementType = ft.getArgTypes()[0];
    TypeNode accType = ft.getRangeType();
    Node x = getElementVar(elementType);
    Node r = getAccVar(accType);
    Node f = mkStep(elementType, accType, apply(n[0], x, r));
    // An initial value that is a fold, as in (bag.fold f (bag.fold f t A) B),
    // is replaced by the value of that fold: its form shows more, for
    // example that it is not null.
    Node init = n[1];
    if (!init.isConst() && !skolems.empty())
    {
      init = rewrite(init.substitute(
          skolems.begin(), skolems.end(), values.begin(), values.end()));
    }
    Node value = mkFoldValue(f, init, n[2], 0);
    sendLemma(Node::null(), k.eqNode(value), InferenceId::BAGS_FOLD_VALUE);
    skolems.push_back(k);
    values.push_back(value);
  }
  for (const Node& s : d_mapCounts)
  {
    activate(s);
  }
  // d_active grows while its folds are distributed
  for (size_t i = 0; i < d_active.size(); i++)
  {
    expand(i);
  }
  // A fold is settled if it is not distributed, so that the last call checks
  // it against the model, or if one of the lemmas of kind (1) for it gives it
  // in terms of settled folds. A constraint such as (= A (bag.map g A)) makes
  // a lemma give a fold over A in terms of itself. Then one fold of such a
  // cycle is checked against the model, which settles the others.
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  std::vector<bool> settled;
  while (true)
  {
    size_t n = d_active.size();
    settled.resize(n);
    bool changed = true;
    while (changed)
    {
      changed = false;
      for (size_t i = 0; i < n; i++)
      {
        if (settled[i])
        {
          continue;
        }
        bool ok = !d_distributed[i];
        for (const std::vector<Node>& parts : d_parts[i])
        {
          bool all = true;
          for (const Node& v : parts)
          {
            std::unordered_map<Node, size_t>::iterator it =
                d_activeIndex.find(v);
            all = all && it != d_activeIndex.end() && settled[it->second];
          }
          ok = ok || all;
        }
        if (ok)
        {
          settled[i] = true;
          changed = true;
        }
      }
    }
    // the last fold that is not settled, one over a bag of the equality
    // engine if there is one
    size_t pick = n;
    bool pickInEe = false;
    for (size_t i = 0; i < n; i++)
    {
      if (settled[i])
      {
        continue;
      }
      bool inEe = ee->hasTerm(d_aggInfo[d_active[i]].d_bag);
      if (pick == n || inEe || !pickInEe)
      {
        pick = i;
        pickInEe = inEe;
      }
    }
    if (pick == n)
    {
      break;
    }
    Trace("bags-fold-debug") << "FoldSolver: " << d_active[pick]
                             << " is in a cycle of lemmas" << std::endl;
    d_distributed[pick] = false;
    expandLeaf(pick);
  }
}

void FoldSolver::expand(size_t i)
{
  NodeManager* nm = nodeManager();
  // a copy, since d_aggInfo grows below
  Agg a = d_aggInfo[d_active[i]];
  if (!a.d_origin.isNull())
  {
    // what is left of a sum after known elements are taken out of it
    return;
  }
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  bool inEe = ee->hasTerm(a.d_bag);
  Node rep = a.d_bag;
  if (inEe)
  {
    rep = ee->getRepresentative(a.d_bag);
  }
  auto isRep = [&](const Node& t) {
    return ee->hasTerm(t) ? ee->getRepresentative(t) == rep : t == rep;
  };
  // Folds are equal if their bags, functions and initial values are, once
  // each term of the equality engine in them is replaced by the
  // representative of its class. Only the first of such folds is
  // distributed.
  std::vector<Node> eqs;
  std::vector<Node> key;
  key.push_back(canonize(a.d_bag, eqs));
  key.push_back(canonize(a.d_fun, eqs));
  if (!a.d_isSum)
  {
    key.push_back(canonize(a.d_init, eqs));
  }
  std::pair<Node, std::vector<Node>>& first =
      d_congruent[nm->mkNode(Kind::SEXPR, key)];
  if (!first.first.isNull())
  {
    eqs.insert(eqs.end(), first.second.begin(), first.second.end());
    Node premise = eqs.empty() ? Node::null() : nm->mkAnd(eqs);
    Node same = a.d_val.eqNode(first.first);
    sendLemma(premise, same, InferenceId::BAGS_FOLD_CONG);
    setDistributed(i, {first.first});
    return;
  }
  first.first = a.d_val;
  first.second = eqs;
  if (a.d_isSum && isNonNegative(a.d_fun))
  {
    Node zero = NodeManager::mkConstRealOrInt(a.d_val.getType(), Rational(0));
    sendLemma(Node::null(),
              nm->mkNode(Kind::GEQ, a.d_val, zero),
              InferenceId::BAGS_FOLD_NON_NEGATIVE);
  }
  if (a.d_isSum && options().bags.bagsFoldLinear && expandLinear(i))
  {
    // the sums of the parts of the weight are distributed in its place
    return;
  }
  if (!a.d_combine.isNull())
  {
    // combining the initial value with the fold does not change the fold
    sendLemma(Node::null(),
              apply(a.d_combine, a.d_init, a.d_val).eqNode(a.d_val),
              InferenceId::BAGS_FOLD_ABSORB);
  }
  // The terms that build the bag: those of its class, or the bag itself if it
  // is not a term of the equality engine. They are collected first: the
  // lemmas are buffered, but making their terms must not interleave with the
  // iteration over the class.
  bool withProducts = options().bags.bagsFoldProduct;
  auto builds = [&a, withProducts](const Node& u) {
    switch (u.getKind())
    {
      case Kind::BAG_EMPTY:
      case Kind::BAG_MAKE:
      case Kind::BAG_UNION_DISJOINT:
      case Kind::BAG_FILTER:
      case Kind::BAG_MAP: return true;
      case Kind::TABLE_PRODUCT:
      case Kind::TABLE_JOIN: return a.d_isSum && withProducts;
      default: return false;
    }
  };
  std::vector<Node> terms;
  if (a.d_depth >= s_maxDepth)
  {
    // not distributed further
  }
  else if (inEe)
  {
    eq::EqClassIterator it = eq::EqClassIterator(rep, ee);
    while (!it.isFinished())
    {
      if (builds(*it))
      {
        terms.push_back(*it);
      }
      ++it;
    }
  }
  else if (builds(a.d_bag))
  {
    terms.push_back(a.d_bag);
  }
  TypeNode elementType = a.d_bag.getType().getBagElementType();
  Node x = getElementVar(elementType);
  uint32_t depth = a.d_depth + 1;
  for (const Node& u : terms)
  {
    if (isCyclic(i, u))
    {
      // A constraint such as (= B (bag.map g (bag.filter p B))) makes u
      // contain a bag above this fold. Distributing over u once more would
      // lead back to a fold over that bag, without end: the fold is compared
      // with the model instead.
      Trace("bags-fold-debug")
          << "FoldSolver: " << a.d_val << " is not distributed over the cyclic "
          << u << std::endl;
      continue;
    }
    Node premise = u == a.d_bag ? Node::null() : a.d_bag.eqNode(u);
    switch (u.getKind())
    {
      case Kind::BAG_EMPTY:
      {
        Node value = a.d_isSum ? NodeManager::mkConstRealOrInt(
                                     a.d_val.getType(), Rational(0))
                               : a.d_init;
        sendLemma(premise, a.d_val.eqNode(value), InferenceId::BAGS_FOLD_EMPTY);
        setDistributed(i, {});
        break;
      }
      case Kind::BAG_MAKE:
      {
        Node e = u[0];
        Node c = u[1];
        Node positive = nm->mkNode(Kind::GEQ, c, d_one);
        if (a.d_isSum)
        {
          // sum(w, (bag e c)) = (ite (>= c 1) (* c (w e)) 0)
          Node zero =
              NodeManager::mkConstRealOrInt(a.d_val.getType(), Rational(0));
          Node value = nm->mkNode(
              Kind::ITE, positive, mkContribution(apply(a.d_fun, e), c), zero);
          sendLemma(premise,
                    a.d_val.eqNode(rewrite(value)),
                    InferenceId::BAGS_FOLD_BAG_MAKE);
          setDistributed(i, {});
          break;
        }
        if (!a.d_combine.isNull())
        {
          // one occurrence of e gives the same as c of them
          Node once = apply(a.d_fun, e, a.d_init);
          Node value = nm->mkNode(Kind::ITE, positive, once, a.d_init);
          sendLemma(premise,
                    a.d_val.eqNode(rewrite(value)),
                    InferenceId::BAGS_FOLD_BAG_MAKE);
          setDistributed(i, {});
          break;
        }
        if (c.isConst())
        {
          const Rational& rc = c.getConst<Rational>();
          if (rc.sgn() > 0 && rc <= Rational(s_maxUnfold))
          {
            // (bag.fold f t (bag e 2)) = (f e (f e t))
            Node value = a.d_init;
            for (uint32_t j = 0, n = rc.getNumerator().toUnsignedInt(); j < n;
                 j++)
            {
              value = apply(a.d_fun, e, value);
            }
            sendLemma(premise,
                      a.d_val.eqNode(value),
                      InferenceId::BAGS_FOLD_BAG_MAKE);
            setDistributed(i, {});
          }
          break;
        }
        // the two smallest cases of a multiplicity that is not a constant
        Node none = nm->mkNode(Kind::IMPLIES,
                               {positive.notNode(), a.d_val.eqNode(a.d_init)});
        Node once = nm->mkNode(
            Kind::IMPLIES,
            {c.eqNode(d_one), a.d_val.eqNode(apply(a.d_fun, e, a.d_init))});
        sendLemma(premise, none.andNode(once), InferenceId::BAGS_FOLD_BAG_MAKE);
        break;
      }
      case Kind::BAG_UNION_DISJOINT:
      {
        if (isRep(u[0]) || isRep(u[1]))
        {
          // one side is empty, which the other rules derive
          break;
        }
        std::vector<Node> unionParts;
        if (a.d_isSum)
        {
          // sum(w, (bag.union_disjoint A B)) = sum(w, A) + sum(w, B)
          Node s1 = mkSum(a.d_fun, u[0], depth);
          Node s2 = mkSum(a.d_fun, u[1], depth);
          sendLemma(premise,
                    a.d_val.eqNode(nm->mkNode(Kind::ADD, s1, s2)),
                    InferenceId::BAGS_FOLD_UNION_DISJOINT);
          activate(s1);
          activate(s2);
          unionParts = {s1, s2};
        }
        else if (!a.d_combine.isNull())
        {
          // (bag.fold f t (bag.union_disjoint A B))
          //   = (h (bag.fold f t A) (bag.fold f t B))
          Node f1 = mkSemilatticeFold(
              a.d_combine, a.d_part, a.d_guard, a.d_init, u[0], depth);
          Node f2 = mkSemilatticeFold(
              a.d_combine, a.d_part, a.d_guard, a.d_init, u[1], depth);
          sendLemma(premise,
                    a.d_val.eqNode(apply(a.d_combine, f1, f2)),
                    InferenceId::BAGS_FOLD_UNION_DISJOINT);
          activate(f1);
          activate(f2);
          unionParts = {f1, f2};
        }
        else
        {
          // (bag.fold f t (bag.union_disjoint A B))
          //   = (bag.fold f (bag.fold f t A) B)
          Node f1 = mkFold(a.d_fun, a.d_init, u[0], depth);
          Node f2 = mkFold(a.d_fun, f1, u[1], depth);
          sendLemma(premise,
                    a.d_val.eqNode(f2),
                    InferenceId::BAGS_FOLD_UNION_DISJOINT);
          activate(f1);
          activate(f2);
          unionParts = {f1, f2};
        }
        setDistributed(i, unionParts);
        break;
      }
      case Kind::BAG_FILTER:
      {
        Node px = apply(u[0], x);
        Node child;
        if (a.d_isSum)
        {
          // sum(w, (bag.filter p A)) = sum((ite (p x) (w x) 0), A)
          Node zero =
              NodeManager::mkConstRealOrInt(a.d_val.getType(), Rational(0));
          Node body = rewrite(nm->mkNode(Kind::ITE, px, a.d_fun[1], zero));
          child = mkSum(mkWeight(elementType, body), u[1], depth);
        }
        else if (!a.d_combine.isNull())
        {
          // the elements that p rejects are not combined
          Node guard = mkWeight(
              elementType, rewrite(nm->mkNode(Kind::AND, px, a.d_guard[1])));
          child = mkSemilatticeFold(
              a.d_combine, a.d_part, guard, a.d_init, u[1], depth);
        }
        else
        {
          // (bag.fold f t (bag.filter p A))
          //   = (bag.fold (lambda ((x E) (r T)) (ite (p x) (f x r) r)) t A)
          TypeNode accType = a.d_val.getType();
          Node r = getAccVar(accType);
          Node body = rewrite(nm->mkNode(Kind::ITE, px, a.d_fun[1], r));
          child =
              mkFold(mkStep(elementType, accType, body), a.d_init, u[1], depth);
        }
        sendLemma(
            premise, a.d_val.eqNode(child), InferenceId::BAGS_FOLD_FILTER);
        activate(child);
        setDistributed(i, {child});
        break;
      }
      case Kind::BAG_MAP:
      {
        TypeNode childType = u[1].getType().getBagElementType();
        Node gx = apply(u[0], getElementVar(childType));
        Node child;
        if (a.d_isSum)
        {
          // sum(w, (bag.map g A)) = sum((w (g x)), A)
          child = mkSum(mkWeight(childType, apply(a.d_fun, gx)), u[1], depth);
        }
        else if (!a.d_combine.isNull())
        {
          Node part = mkWeight(childType, apply(a.d_part, gx));
          Node guard = mkWeight(childType, apply(a.d_guard, gx));
          child = mkSemilatticeFold(
              a.d_combine, part, guard, a.d_init, u[1], depth);
        }
        else
        {
          // (bag.fold f t (bag.map g A))
          //   = (bag.fold (lambda ((x E) (r T)) (f (g x) r)) t A)
          TypeNode accType = a.d_val.getType();
          Node r = getAccVar(accType);
          child = mkFold(mkStep(childType, accType, apply(a.d_fun, gx, r)),
                         a.d_init,
                         u[1],
                         depth);
        }
        sendLemma(premise, a.d_val.eqNode(child), InferenceId::BAGS_FOLD_MAP);
        activate(child);
        setDistributed(i, {child});
        break;
      }
      case Kind::TABLE_JOIN:
      {
        // sum(w, ((_ table.join m n) A B))
        //   = sum((ite (= (m-th column of x) (n-th column of B's part of x))
        //              (w x) 0),
        //         (table.product A B))
        std::vector<Node> columns = datatypes::TupleUtils::getTupleElements(x);
        size_t leftLength = u[0].getType().getBagElementType().getTupleLength();
        const std::vector<uint32_t>& indices =
            u.getOperator().getConst<ProjectOp>().getIndices();
        std::vector<Node> conds;
        for (size_t j = 0, nj = indices.size(); j + 1 < nj; j += 2)
        {
          conds.push_back(
              columns[indices[j]].eqNode(columns[leftLength + indices[j + 1]]));
        }
        Node zero =
            NodeManager::mkConstRealOrInt(a.d_val.getType(), Rational(0));
        Node body =
            rewrite(nm->mkNode(Kind::ITE, nm->mkAnd(conds), a.d_fun[1], zero));
        Node product = nm->mkNode(Kind::TABLE_PRODUCT, u[0], u[1]);
        Node child = mkSum(mkWeight(elementType, body), product, depth);
        sendLemma(
            premise, a.d_val.eqNode(child), InferenceId::BAGS_FOLD_PRODUCT);
        activate(child);
        setDistributed(i, {child});
        break;
      }
      case Kind::TABLE_PRODUCT:
      {
        if (!expandProduct(i, u, premise)
            && options().bags.bagsFoldNestedProduct)
        {
          nestProduct(i, u, premise);
        }
        break;
      }
      default: break;
    }
  }
  if (!d_distributed[i])
  {
    expandLeaf(i);
  }
}

void FoldSolver::getLinearParts(const Node& w,
                                const Rational& coeff,
                                std::vector<Node>& conds,
                                std::map<Node, Rational>& parts)
{
  NodeManager* nm = nodeManager();
  switch (w.getKind())
  {
    case Kind::ADD:
    {
      for (const Node& c : w)
      {
        getLinearParts(c, coeff, conds, parts);
      }
      return;
    }
    case Kind::MULT:
    {
      // a constant factor
      if (w.getNumChildren() == 2 && w[0].isConst())
      {
        getLinearParts(w[1], coeff * w[0].getConst<Rational>(), conds, parts);
        return;
      }
      break;
    }
    case Kind::ITE:
    {
      conds.push_back(w[0]);
      getLinearParts(w[1], coeff, conds, parts);
      conds.back() = w[0].notNode();
      getLinearParts(w[2], coeff, conds, parts);
      conds.pop_back();
      return;
    }
    default: break;
  }
  // a constant c is c times the weight 1
  Rational c = coeff;
  Node t = w;
  if (w.isConst())
  {
    c = c * w.getConst<Rational>();
    t = NodeManager::mkConstRealOrInt(w.getType(), Rational(1));
  }
  if (c.isZero())
  {
    return;
  }
  if (!conds.empty())
  {
    Node zero = NodeManager::mkConstRealOrInt(w.getType(), Rational(0));
    t = nm->mkNode(Kind::ITE, nm->mkAnd(conds), t, zero);
  }
  parts[rewrite(t)] += c;
}

bool FoldSolver::expandLinear(size_t i)
{
  NodeManager* nm = nodeManager();
  // a copy, since d_aggInfo grows below
  Agg a = d_aggInfo[d_active[i]];
  std::map<Node, Rational> parts;
  std::vector<Node> conds;
  getLinearParts(a.d_fun[1], Rational(1), conds, parts);
  if (parts.size() == 1 && parts.begin()->first == a.d_fun[1]
      && parts.begin()->second.isOne())
  {
    return false;
  }
  TypeNode elementType = a.d_bag.getType().getBagElementType();
  TypeNode sumType = a.d_val.getType();
  std::vector<Node> terms;
  std::vector<Node> sums;
  for (const std::pair<const Node, Rational>& p : parts)
  {
    if (p.second.isZero())
    {
      continue;
    }
    Node s = mkSum(mkWeight(elementType, p.first), a.d_bag, a.d_depth + 1);
    if (s == a.d_val)
    {
      // the weight is a multiple of itself: nothing simpler
      return false;
    }
    sums.push_back(s);
    terms.push_back(p.second.isOne() ? s
                                     : nm->mkNode(Kind::MULT,
                                                  NodeManager::mkConstRealOrInt(
                                                      sumType, p.second),
                                                  s));
  }
  Node value =
      terms.empty()
          ? NodeManager::mkConstRealOrInt(sumType, Rational(0))
          : (terms.size() == 1 ? terms[0] : nm->mkNode(Kind::ADD, terms));
  sendLemma(Node::null(), a.d_val.eqNode(value), InferenceId::BAGS_FOLD_LINEAR);
  for (const Node& s : sums)
  {
    activate(s);
  }
  setDistributed(i, sums);
  return true;
}

void FoldSolver::expandLeaf(size_t i)
{
  // a copy, since d_aggInfo grows below
  Agg a = d_aggInfo[d_active[i]];
  if (!d_state.getEqualityEngine()->hasTerm(a.d_bag))
  {
    // The bag becomes a term of the equality engine, so that its elements
    // become known.
    Node bagSkolem = SkolemManager::mkPurifySkolem(a.d_bag);
    sendLemma(
        Node::null(), a.d_bag.eqNode(bagSkolem), InferenceId::BAGS_SKOLEM);
    return;
  }
  if (!a.d_isSum)
  {
    return;
  }
  // If the weight is zero for every element but c, as in
  // (ite (= x c) (g x) 0), the sum is what c adds to it.
  Node only = getOnlyElement(a.d_fun);
  if (!only.isNull())
  {
    Node value = mkElementContribution(apply(a.d_fun, only), only, a.d_bag);
    sendLemma(Node::null(), a.d_val.eqNode(value), InferenceId::BAGS_FOLD_ONLY);
    setDistributed(i, {});
    return;
  }
  // If elements were taken out of the sum, what is left of it stands for it.
  std::unordered_map<Node, Peel>::iterator itp = d_peel.find(a.d_val);
  if (itp == d_peel.end() || itp->second.d_rests.empty())
  {
    return;
  }
  const Peel& p = itp->second;
  for (size_t j = 0, n = p.d_rests.size(); j < n; j++)
  {
    if (!p.d_lemmas[j].isNull())
    {
      sendLemma(Node::null(), p.d_lemmas[j], InferenceId::BAGS_FOLD_PEEL);
    }
  }
  setDistributed(i, {p.d_rests.back()});
  activate(p.d_rests.back());
}

bool FoldSolver::isSet(const Node& bag)
{
  if (bag.getKind() == Kind::BAG_SETOF)
  {
    return true;
  }
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  if (!ee->hasTerm(bag))
  {
    return false;
  }
  eq::EqClassIterator it = eq::EqClassIterator(ee->getRepresentative(bag), ee);
  while (!it.isFinished())
  {
    if ((*it).getKind() == Kind::BAG_SETOF)
    {
      return true;
    }
    ++it;
  }
  return false;
}

Node FoldSolver::mkElementContribution(const Node& we,
                                       const Node& e,
                                       const Node& bag)
{
  NodeManager* nm = nodeManager();
  Node count = nm->mkNode(Kind::BAG_COUNT, e, bag);
  if (isLinearWeight(we) || !isSet(bag))
  {
    return mkContribution(we, count);
  }
  // an element of a set occurs once
  Node zero = NodeManager::mkConstRealOrInt(we.getType(), Rational(0));
  return nm->mkNode(Kind::ITE, nm->mkNode(Kind::GEQ, count, d_one), we, zero);
}

Node FoldSolver::getOnlyElement(const Node& w)
{
  std::unordered_map<Node, Node>::iterator itc = d_onlyElement.find(w);
  if (itc != d_onlyElement.end())
  {
    return itc->second;
  }
  Node x = w[0][0];
  // is t the variable x, or the tuple of all the columns of x in order?
  auto isX = [&x](const Node& t) {
    if (t == x)
    {
      return true;
    }
    if (t.getKind() != Kind::APPLY_CONSTRUCTOR || !x.getType().isTuple()
        || !CVC5_EQUAL(t.getType(), x.getType()))
    {
      return false;
    }
    for (size_t i = 0, n = t.getNumChildren(); i < n; i++)
    {
      if (t[i] != datatypes::TupleUtils::nthElementOfTuple(x, i))
      {
        return false;
      }
    }
    return true;
  };
  // the term c of a conjunct (= x c) of cond, if there is one
  auto equalTo = [&](const Node& cond) {
    std::vector<Node> visit;
    visit.push_back(cond);
    while (!visit.empty())
    {
      Node cur = visit.back();
      visit.pop_back();
      if (cur.getKind() == Kind::AND)
      {
        visit.insert(visit.end(), cur.begin(), cur.end());
      }
      else if (cur.getKind() == Kind::EQUAL)
      {
        for (size_t side = 0; side < 2; side++)
        {
          if (isX(cur[side]) && !expr::hasSubterm(cur[1 - side], x))
          {
            return Node(cur[1 - side]);
          }
        }
      }
    }
    return Node::null();
  };
  // every condition under which w is not zero has the conjunct (= x c)
  Node c;
  std::map<Node, std::vector<Node>> leaves;
  std::vector<Node> path;
  getLeaves(w[1], path, leaves);
  bool ok = !leaves.empty();
  for (const std::pair<const Node, std::vector<Node>>& l : leaves)
  {
    for (const Node& cond : l.second)
    {
      Node ci = equalTo(cond);
      ok = ok && !ci.isNull() && (c.isNull() || c == ci);
      c = ci;
    }
  }
  Node ret = ok ? c : Node::null();
  d_onlyElement[w] = ret;
  return ret;
}

bool FoldSolver::expandProduct(size_t i, const Node& u, const Node& premise)
{
  NodeManager* nm = nodeManager();
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  // a copy, since d_aggInfo grows below
  Agg a = d_aggInfo[d_active[i]];
  uint32_t depth = a.d_depth + 1;
  TypeNode elementType = u.getType().getBagElementType();
  TypeNode sumType = a.d_val.getType();
  Node zero = NodeManager::mkConstRealOrInt(sumType, Rational(0));
  for (size_t side = 0; side < 2; side++)
  {
    // a term that builds this side of the product
    Node arg = u[side];
    Node other = u[1 - side];
    Node t;
    auto builds = [](const Node& n) {
      switch (n.getKind())
      {
        case Kind::BAG_EMPTY:
        case Kind::BAG_MAKE:
        case Kind::BAG_UNION_DISJOINT:
        case Kind::BAG_FILTER:
        case Kind::BAG_MAP: return true;
        default: return false;
      }
    };
    if (ee->hasTerm(arg))
    {
      Node rep = ee->getRepresentative(arg);
      eq::EqClassIterator it = eq::EqClassIterator(rep, ee);
      while (!it.isFinished() && t.isNull())
      {
        Node n = *it;
        // not a union with the side itself, nor a filter or map of it
        bool loops = false;
        for (size_t c = n.getKind() == Kind::BAG_UNION_DISJOINT ? 0 : 1,
                    nc = n.getNumChildren();
             builds(n) && n.getKind() != Kind::BAG_MAKE && c < nc;
             c++)
        {
          loops = loops
                  || (ee->hasTerm(n[c]) && ee->getRepresentative(n[c]) == rep);
        }
        if (builds(n) && !loops)
        {
          t = n;
        }
        ++it;
      }
    }
    else if (builds(arg))
    {
      t = arg;
    }
    if (t.isNull())
    {
      continue;
    }
    std::vector<Node> premises;
    if (!premise.isNull())
    {
      premises.push_back(premise);
    }
    if (t != arg)
    {
      premises.push_back(arg.eqNode(t));
    }
    Node prem = premises.empty() ? Node::null() : nm->mkAnd(premises);
    // (table.product l r), where l or r replaces this side
    auto mkProduct = [&](const Node& n) {
      return side == 0 ? nm->mkNode(Kind::TABLE_PRODUCT, n, other)
                       : nm->mkNode(Kind::TABLE_PRODUCT, other, n);
    };
    // The parts of a row x of a product that come from each side.
    size_t leftLength = u[0].getType().getBagElementType().getTupleLength();
    auto parts = [&](const Node& x, const TypeNode& argType) {
      std::vector<Node> columns = datatypes::TupleUtils::getTupleElements(x);
      size_t length = columns.size();
      TypeNode otherType = other.getType().getBagElementType();
      size_t argLength = argType.getTupleLength();
      Node argPart, otherPart;
      if (side == 0)
      {
        argPart = datatypes::TupleUtils::constructTupleFromElements(
            argType, columns, 0, argLength - 1);
        otherPart = datatypes::TupleUtils::constructTupleFromElements(
            otherType, columns, argLength, length - 1);
      }
      else
      {
        size_t otherLength = length - argLength;
        otherPart = datatypes::TupleUtils::constructTupleFromElements(
            otherType, columns, 0, otherLength - 1);
        argPart = datatypes::TupleUtils::constructTupleFromElements(
            argType, columns, otherLength, length - 1);
      }
      return std::make_pair(argPart, otherPart);
    };
    // the row of the product with the given parts
    auto mkRow = [&](const Node& argPart, const Node& otherPart) {
      return side == 0 ? datatypes::TupleUtils::concatTuples(
                             elementType, argPart, otherPart)
                       : datatypes::TupleUtils::concatTuples(
                             elementType, otherPart, argPart);
    };
    (void)leftLength;
    TypeNode argType = arg.getType().getBagElementType();
    Node x = getElementVar(elementType);
    switch (t.getKind())
    {
      case Kind::BAG_EMPTY:
      {
        sendLemma(prem, a.d_val.eqNode(zero), InferenceId::BAGS_FOLD_PRODUCT);
        setDistributed(i, {});
        return true;
      }
      case Kind::BAG_UNION_DISJOINT:
      {
        // sum(w, (table.product (bag.union_disjoint A B) C))
        //   = sum(w, (table.product A C)) + sum(w, (table.product B C))
        Node s1 = mkSum(a.d_fun, mkProduct(t[0]), depth);
        Node s2 = mkSum(a.d_fun, mkProduct(t[1]), depth);
        sendLemma(prem,
                  a.d_val.eqNode(nm->mkNode(Kind::ADD, s1, s2)),
                  InferenceId::BAGS_FOLD_PRODUCT);
        activate(s1);
        activate(s2);
        setDistributed(i, {s1, s2});
        return true;
      }
      case Kind::BAG_FILTER:
      {
        // sum(w, (table.product (bag.filter p A) C))
        //   = sum((ite (p (A's part of x)) (w x) 0), (table.product A C))
        Node px = apply(t[0], parts(x, argType).first);
        Node body = rewrite(nm->mkNode(Kind::ITE, px, a.d_fun[1], zero));
        Node weight = mkWeight(elementType, body);
        Node product = mkProduct(t[1]);
        Node child = mkSum(weight, product, depth);
        sendLemma(prem, a.d_val.eqNode(child), InferenceId::BAGS_FOLD_PRODUCT);
        activate(child);
        setDistributed(i, {child});
        return true;
      }
      case Kind::BAG_MAP:
      {
        // sum(w, (table.product (bag.map g A) C))
        //   = sum((w (row of (g (A's part of x)) and C's part of x)),
        //         (table.product A C))
        Node product = mkProduct(t[1]);
        TypeNode childElementType = product.getType().getBagElementType();
        Node y = getElementVar(childElementType);
        std::pair<Node, Node> ps = parts(y, t[1].getType().getBagElementType());
        Node row = mkRow(apply(t[0], ps.first), ps.second);
        Node child = mkSum(
            mkWeight(childElementType, apply(a.d_fun, row)), product, depth);
        sendLemma(prem, a.d_val.eqNode(child), InferenceId::BAGS_FOLD_PRODUCT);
        activate(child);
        setDistributed(i, {child});
        return true;
      }
      case Kind::BAG_MAKE:
      {
        // sum(w, (table.product (bag e c) C))
        //   = (ite (>= c 1) (* c sum((w (row of e and x)), C)) 0)
        TypeNode otherType = other.getType().getBagElementType();
        Node y = getElementVar(otherType);
        Node child = mkSum(
            mkWeight(otherType, apply(a.d_fun, mkRow(t[0], y))), other, depth);
        Node positive = nm->mkNode(Kind::GEQ, t[1], d_one);
        Node value = nm->mkNode(
            Kind::ITE, positive, nm->mkNode(Kind::MULT, t[1], child), zero);
        sendLemma(prem,
                  a.d_val.eqNode(rewrite(value)),
                  InferenceId::BAGS_FOLD_PRODUCT);
        activate(child);
        setDistributed(i, {child});
        return true;
      }
      default: break;
    }
  }
  return false;
}

void FoldSolver::nestProduct(size_t i, const Node& u, const Node& premise)
{
  NodeManager* nm = nodeManager();
  // a copy, since d_aggInfo grows below
  Agg a = d_aggInfo[d_active[i]];
  // The outer sum is over the same argument for (table.product A B) and
  // (table.product B A), so that sums over the two can be compared.
  size_t outer = u[0] <= u[1] ? 0 : 1;
  const Node& outerBag = u[outer];
  const Node& innerBag = u[1 - outer];
  TypeNode rowType = u.getType().getBagElementType();
  TypeNode outerType = outerBag.getType().getBagElementType();
  TypeNode innerType = innerBag.getType().getBagElementType();
  TypeNode sumType = a.d_val.getType();
  Node x = getElementVar(outerType);
  Node y = getSecondElementVar(innerType);
  Node row = outer == 0 ? datatypes::TupleUtils::concatTuples(rowType, x, y)
                        : datatypes::TupleUtils::concatTuples(rowType, y, x);
  Node zero = NodeManager::mkConstRealOrInt(sumType, Rational(0));
  Node wxy = apply(a.d_fun, row);
  // If the weight is (ite (and c1 ... cn) v 0), the conditions on x alone
  // are tested once for x, not once for each row.
  std::vector<Node> outerConds;
  Node innerBody = wxy;
  std::map<Node, std::vector<Node>> leaves;
  std::vector<Node> path;
  getLeaves(wxy, path, leaves);
  if (leaves.size() == 1 && leaves.begin()->second.size() == 1)
  {
    std::vector<Node> innerConds;
    std::vector<Node> visit;
    visit.push_back(leaves.begin()->second[0]);
    while (!visit.empty())
    {
      Node cur = visit.back();
      visit.pop_back();
      if (cur.getKind() == Kind::AND)
      {
        visit.insert(visit.end(), cur.begin(), cur.end());
      }
      else if (expr::hasSubterm(cur, y))
      {
        innerConds.push_back(cur);
      }
      else if (!cur.isConst() || !cur.getConst<bool>())
      {
        outerConds.push_back(cur);
      }
    }
    innerBody = leaves.begin()->first;
    if (!innerConds.empty())
    {
      innerBody = nm->mkNode(Kind::ITE, nm->mkAnd(innerConds), innerBody, zero);
    }
  }
  Node r = getAccVar(sumType);
  Node step = nm->mkNode(Kind::LAMBDA,
                         {nm->mkNode(Kind::BOUND_VAR_LIST, y, r),
                          nm->mkNode(Kind::ADD, r, innerBody)});
  Node inner = nm->mkNode(Kind::BAG_FOLD, step, zero, innerBag);
  Node body = outerConds.empty()
                  ? inner
                  : nm->mkNode(Kind::ITE, nm->mkAnd(outerConds), inner, zero);
  Node child = mkSum(mkWeight(outerType, body), outerBag, a.d_depth + 1);
  sendLemma(premise, a.d_val.eqNode(child), InferenceId::BAGS_FOLD_PRODUCT);
  activate(child);
  setDistributed(i, {child});
}

bool FoldSolver::peel(const Node& sum, const Node& e)
{
  NodeManager* nm = nodeManager();
  // a copy, since d_aggInfo grows below
  Agg a = d_aggInfo[sum];
  Assert(a.d_isSum && a.d_origin.isNull());
  Peel& p = d_peel[sum];
  if (!p.d_known.insert(e).second)
  {
    return false;
  }
  // sum(w, A) = (* (w e) (bag.count e A)) + sum(w', A)
  // where (w' x) is (ite (= x e) 0 (w x)), and e is one more element in
  //   (w' x) = (ite (or (= x e1) ... (= x e)) 0 (w x))
  TypeNode elementType = a.d_bag.getType().getBagElementType();
  TypeNode sumType = a.d_val.getType();
  Node x = getElementVar(elementType);
  Node zero = NodeManager::mkConstRealOrInt(sumType, Rational(0));
  Node cur = p.d_rests.empty() ? sum : p.d_rests.back();
  Node we = apply(d_aggInfo[cur].d_fun, e);
  p.d_elements.push_back(e);
  std::vector<Node> excluded;
  for (const Node& ei : p.d_elements)
  {
    excluded.push_back(x.eqNode(ei));
  }
  Node w = mkWeight(
      elementType, nm->mkNode(Kind::ITE, nm->mkOr(excluded), zero, a.d_fun[1]));
  Node rest = mkSum(w, a.d_bag, a.d_depth);
  d_aggInfo[rest].d_origin = a.d_fun;
  d_aggInfo[rest].d_root = sum;
  p.d_rests.push_back(rest);
  p.d_weights.push_back(we);
  p.d_fixed.emplace_back();
  bool linear = isLinearWeight(we) || isSet(a.d_bag);
  // if (w e) is not built from constants and e may occur more than once, the
  // product is not linear, and the lemma is sent at last call for the
  // multiplicity of the model
  p.d_lemmas.push_back(
      linear ? cur.eqNode(nm->mkNode(
                   Kind::ADD, mkElementContribution(we, e, a.d_bag), rest))
             : Node::null());
  if (isNonNegative(a.d_fun))
  {
    sendLemma(Node::null(),
              nm->mkNode(Kind::GEQ, rest, zero),
              InferenceId::BAGS_FOLD_NON_NEGATIVE);
  }
  // First try without another element: what is left of the sum is zero.
  Node none = rewrite(rest.eqNode(zero));
  if (sendLemma(Node::null(),
                nm->mkNode(Kind::OR, none, none.notNode()),
                InferenceId::BAGS_FOLD_CLOSE))
  {
    d_im.addPendingPhaseRequirement(none, true);
  }
  if (linear)
  {
    return sendLemma(
        Node::null(), p.d_lemmas.back(), InferenceId::BAGS_FOLD_PEEL);
  }
  // The product of the weight and the multiplicity of e is not linear.
  // First try with e occurring once:
  //   (=> (= (bag.count e A) 1) (= sum(w, A) (+ (w e) sum(w', A))))
  Node count = nm->mkNode(Kind::BAG_COUNT, e, a.d_bag);
  Node once = count.eqNode(d_one);
  Node eq = cur.eqNode(nm->mkNode(Kind::ADD, we, rest));
  p.d_fixed.back().insert(d_one);
  bool sent = sendLemma(once, eq, InferenceId::BAGS_FOLD_PEEL);
  if (sendLemma(Node::null(),
                nm->mkNode(Kind::OR, once, once.notNode()),
                InferenceId::BAGS_FOLD_CLOSE))
  {
    d_im.addPendingPhaseRequirement(once, true);
  }
  return sent;
}

//------------------------------------------------------------ last call

const FoldSolver::BagModel& FoldSolver::getBagModel(TheoryModel* m,
                                                    const Node& bag)
{
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  Node rep = bag;
  if (ee->hasTerm(bag))
  {
    rep = ee->getRepresentative(bag);
  }
  std::map<Node, BagModel>::iterator it = d_bagModels.find(rep);
  if (it != d_bagModels.end())
  {
    return it->second;
  }
  BagModel& bm = d_bagModels[rep];
  if (!ee->hasTerm(bag))
  {
    return bm;
  }
  for (const std::pair<Node, Node>& p : d_state.getElementCountPairs(rep))
  {
    Node cv = m->getValue(p.second);
    if (!cv.isConst() || cv.getConst<Rational>().sgn() <= 0)
    {
      continue;
    }
    Node ev = m->getValue(p.first);
    std::map<Node, Node>::iterator itt = bm.d_terms.find(ev);
    if (itt == bm.d_terms.end())
    {
      bm.d_terms[ev] = p.first;
      bm.d_counts[ev] = cv.getConst<Rational>();
    }
    else
    {
      // two elements that are not known to be equal have the same value
      d_sameValue.emplace_back(itt->second, p.first);
    }
  }
  return bm;
}

const std::vector<Node>& FoldSolver::getParameters(const Node& w)
{
  std::unordered_map<Node, std::vector<Node>>::iterator it =
      d_parameters.find(w);
  if (it != d_parameters.end())
  {
    return it->second;
  }
  std::vector<Node>& ret = d_parameters[w];
  // the largest subterms of the body that do not depend on the element
  std::unordered_set<Node> visited;
  std::vector<Node> visit;
  visit.push_back(w[1]);
  while (!visit.empty())
  {
    Node cur = visit.back();
    visit.pop_back();
    if (!visited.insert(cur).second || cur.isConst()
        || cur.getKind() == Kind::BOUND_VARIABLE
        || cur.getKind() == Kind::BOUND_VAR_LIST)
    {
      continue;
    }
    if (!expr::hasFreeVar(cur))
    {
      ret.push_back(cur);
      continue;
    }
    visit.insert(visit.end(), cur.begin(), cur.end());
  }
  return ret;
}

void FoldSolver::addToSignature(const Node& t, std::set<Node>& signature)
{
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  // the terms to visit, with the number of steps from t
  std::vector<std::pair<Node, size_t>> visit;
  visit.emplace_back(t, 0);
  while (!visit.empty())
  {
    std::pair<Node, size_t> cur = visit.back();
    visit.pop_back();
    const Node& c = cur.first;
    if (c.isConst() || c.isClosure() || c.getType().isFunction())
    {
      continue;
    }
    bool inEe = ee->hasTerm(c);
    Node r = c;
    if (inEe)
    {
      r = ee->getRepresentative(c);
    }
    if (!signature.insert(r).second || cur.second >= s_maxSignatureDepth)
    {
      continue;
    }
    // the subterms of the terms that are equal to c
    std::vector<Node> terms;
    if (inEe)
    {
      eq::EqClassIterator it = eq::EqClassIterator(r, ee);
      while (!it.isFinished())
      {
        terms.push_back(*it);
        ++it;
      }
    }
    else
    {
      terms.push_back(c);
    }
    for (const Node& u : terms)
    {
      if (u.isClosure())
      {
        continue;
      }
      for (const Node& child : u)
      {
        visit.emplace_back(child, cur.second + 1);
      }
    }
  }
}

Node FoldSolver::getSupport(const Node& w)
{
  std::unordered_map<Node, Node>::iterator it = d_support.find(w);
  if (it != d_support.end())
  {
    return it->second;
  }
  std::map<Node, std::vector<Node>> leaves;
  std::vector<Node> path;
  getLeaves(w[1], path, leaves);
  std::vector<Node> conds;
  for (const std::pair<const Node, std::vector<Node>>& l : leaves)
  {
    conds.insert(conds.end(), l.second.begin(), l.second.end());
  }
  Node ret = rewrite(nodeManager()->mkOr(conds));
  d_support[w] = ret;
  return ret;
}

bool FoldSolver::isLinearWeight(const Node& w)
{
  switch (w.getKind())
  {
    case Kind::CONST_INTEGER:
    case Kind::CONST_RATIONAL: return true;
    case Kind::ITE: return isLinearWeight(w[1]) && isLinearWeight(w[2]);
    case Kind::TO_REAL: return isLinearWeight(w[0]);
    case Kind::ADD:
    case Kind::MULT:
    {
      for (const Node& c : w)
      {
        if (!isLinearWeight(c))
        {
          return false;
        }
      }
      return true;
    }
    default: return false;
  }
}

void FoldSolver::getLeaves(const Node& w,
                           std::vector<Node>& path,
                           std::map<Node, std::vector<Node>>& leaves)
{
  NodeManager* nm = nodeManager();
  if (w.getKind() == Kind::ITE)
  {
    path.push_back(w[0]);
    getLeaves(w[1], path, leaves);
    path.back() = w[0].notNode();
    getLeaves(w[2], path, leaves);
    path.pop_back();
    return;
  }
  if (w.isConst() && w.getConst<Rational>().isZero())
  {
    return;
  }
  leaves[w].push_back(nm->mkAnd(path));
}

Node FoldSolver::mkContribution(const Node& w, const Node& count)
{
  NodeManager* nm = nodeManager();
  if (w.getKind() == Kind::ADD)
  {
    std::vector<Node> children;
    for (const Node& c : w)
    {
      children.push_back(mkContribution(c, count));
    }
    return nm->mkNode(Kind::ADD, children);
  }
  if (w.getKind() == Kind::MULT && w.getNumChildren() == 2 && w[0].isConst())
  {
    // (* 2 (ite c 1 0)) * count = (* 2 ((ite c 1 0) * count))
    return nm->mkNode(Kind::MULT, w[0], mkContribution(w[1], count));
  }
  // The values of w other than zero, each with the conditions under which w
  // has it. This writes (ite c1 (ite c2 1 0) 0) as (ite (and c1 c2) 1 0).
  std::map<Node, std::vector<Node>> leaves;
  std::vector<Node> path;
  getLeaves(w, path, leaves);
  Node zero = NodeManager::mkConstRealOrInt(w.getType(), Rational(0));
  std::vector<Node> terms;
  for (const std::pair<const Node, std::vector<Node>>& l : leaves)
  {
    Node value = l.first;
    if (!count.isConst() || !count.getConst<Rational>().isOne())
    {
      value = value.isConst() && value.getConst<Rational>().isOne()
                  ? count
                  : nm->mkNode(Kind::MULT, value, count);
    }
    Node cond = rewrite(nm->mkOr(l.second));
    terms.push_back(cond.isConst() && cond.getConst<bool>()
                        ? value
                        : nm->mkNode(Kind::ITE, cond, value, zero));
  }
  if (terms.empty())
  {
    return zero;
  }
  return terms.size() == 1 ? terms[0] : nm->mkNode(Kind::ADD, terms);
}

void FoldSolver::checkLastCall(TheoryModel* m)
{
  Trace("bags-fold-round") << "FoldSolver: last call, " << d_active.size()
                           << " folds" << std::endl;
  d_bagModels.clear();
  d_sameValue.clear();
  d_incomplete = false;
  d_reused = false;
  if (TraceIsOn("bags-fold-state"))
  {
    // the bags of the equality engine and their elements, by type
    std::map<TypeNode, std::pair<size_t, size_t>> counts;
    for (const Node& bag : d_state.getBags())
    {
      std::pair<size_t, size_t>& c = counts[bag.getType()];
      c.first++;
      c.second += d_state.getElementCountPairs(bag).size();
    }
    for (const std::pair<const TypeNode, std::pair<size_t, size_t>>& c : counts)
    {
      Trace("bags-fold-state")
          << "FoldSolver: " << c.second.first << " bags with "
          << c.second.second << " elements of type " << c.first << std::endl;
    }
  }
  if (TraceIsOn("bags-fold-debug"))
  {
    for (size_t i = 0, n = d_active.size(); i < n; i++)
    {
      Trace("bags-fold-debug")
          << "  " << d_active[i] << " = " << m->getValue(d_active[i])
          << (d_distributed[i] ? " (distributed)" : "") << std::endl;
    }
  }
  // A sum whose known elements were taken out is checked through what is
  // left of it, unless a lemma that takes an element out is still missing
  // for the multiplicity of the model.
  d_missingPeels.clear();
  std::unordered_set<Node> notInEffect;
  for (size_t i = 0, n = d_active.size(); i < n; i++)
  {
    std::unordered_map<Node, Peel>::iterator it = d_peel.find(d_active[i]);
    if (it == d_peel.end() || it->second.d_rests.empty())
    {
      continue;
    }
    std::vector<Node> missing = getMissingPeels(m, d_active[i], false);
    if (!missing.empty())
    {
      d_missingPeels[i] = missing;
      notInEffect.insert(it->second.d_rests.back());
    }
  }
  // the folds no lemma of kind (1) distributes, sums by the types of their
  // elements and values
  std::map<std::pair<TypeNode, TypeNode>, std::vector<size_t>> sums;
  std::vector<size_t> folds;
  for (size_t i = 0, n = d_active.size(); i < n; i++)
  {
    if (d_missingPeels.find(i) == d_missingPeels.end()
        && (d_distributed[i]
            || notInEffect.find(d_active[i]) != notInEffect.end()))
    {
      continue;
    }
    const Agg& a = d_aggInfo[d_active[i]];
    if (a.d_isSum)
    {
      TypeNode elementType = a.d_bag.getType().getBagElementType();
      sums[std::make_pair(elementType, a.d_val.getType())].push_back(i);
    }
    else
    {
      folds.push_back(i);
    }
  }
  // The bags of the folds, in the model. If two of their elements have the
  // same value and are not known to be equal, split on whether they are.
  d_sameValue.clear();
  for (size_t i = 0, n = d_active.size(); i < n; i++)
  {
    if (!d_distributed[i])
    {
      getBagModel(m, d_aggInfo[d_active[i]].d_bag);
    }
  }
  for (const std::pair<Node, Node>& p : d_sameValue)
  {
    Node eq = rewrite(p.first.eqNode(p.second));
    Node split = nodeManager()->mkNode(Kind::OR, eq, eq.notNode());
    if (sendLemma(Node::null(), split, InferenceId::BAGS_FOLD_SAME_VALUE))
    {
      d_im.addPendingPhaseRequirement(eq, true);
    }
  }
  if (d_im.hasPendingLemma())
  {
    return;
  }
  if (!d_sameValue.empty())
  {
    d_incomplete = true;
  }
  for (const auto& family : sums)
  {
    checkSums(m, family.first.first, family.second);
  }
  if (!d_im.hasPendingLemma())
  {
    checkFolds(m, folds);
  }
  if (d_incomplete && !d_im.hasPendingLemma())
  {
    d_im.setModelUnsound(IncompleteId::BAGS_FOLD);
  }
}

std::vector<Node> FoldSolver::getMissingPeels(TheoryModel* m,
                                              const Node& sum,
                                              bool sending)
{
  NodeManager* nm = nodeManager();
  std::vector<Node> missing;
  const Agg& a = d_aggInfo[sum];
  Peel& p = d_peel[sum];
  const BagModel& bm = getBagModel(m, a.d_bag);
  Node cur = sum;
  for (size_t j = 0, np = p.d_rests.size(); j < np; j++)
  {
    if (p.d_lemmas[j].isNull())
    {
      const Node& e = p.d_elements[j];
      Node count = nm->mkNode(Kind::BAG_COUNT, e, a.d_bag);
      if (sending && p.d_fixed[j].size() >= s_maxFixedCounts)
      {
        // The multiplicity keeps changing: state the product itself, which
        // is not linear.
        p.d_lemmas[j] = cur.eqNode(nm->mkNode(
            Kind::ADD, mkContribution(p.d_weights[j], count), p.d_rests[j]));
        missing.push_back(p.d_lemmas[j]);
      }
      else
      {
        // (=> (= (bag.count e A) c)
        //     (= sum(w, A) (+ (* c (w e)) sum(w', A))))
        // for the multiplicity c of e in the model
        std::map<Node, Rational>::const_iterator itc =
            bm.d_counts.find(m->getValue(e));
        Node c = nm->mkConstInt(itc == bm.d_counts.end() ? Rational(0)
                                                         : itc->second);
        Node part = c == d_one
                        ? p.d_weights[j]
                        : rewrite(nm->mkNode(Kind::MULT, c, p.d_weights[j]));
        Node eq = cur.eqNode(nm->mkNode(Kind::ADD, part, p.d_rests[j]));
        Node lemma = nm->mkNode(Kind::IMPLIES, count.eqNode(c), eq);
        if (d_sent.find(lemma) == d_sent.end())
        {
          missing.push_back(lemma);
          if (sending)
          {
            p.d_fixed[j].insert(c);
          }
        }
      }
    }
    cur = p.d_rests[j];
  }
  return missing;
}

void FoldSolver::checkSums(TheoryModel* m,
                           const TypeNode& tn,
                           const std::vector<size_t>& sums)
{
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  size_t n = sums.size();
  // the values of the sums, and the classes of their bags
  std::vector<Rational> u(n);
  // the values of the sums they are what is left of
  std::vector<Rational> uroot(n);
  std::vector<Node> reps(n);
  std::vector<bool> nonNegative(n);
  // is the weight built from constants, as that of a count is?
  std::vector<bool> constantWeight(n);
  // the classes of the parameters of the weights
  std::vector<std::set<Node>> signature(n);
  // the elements of the model's bags, by value
  std::map<Node, Node> pool;
  for (size_t i = 0; i < n; i++)
  {
    const Agg& a = d_aggInfo[d_active[sums[i]]];
    nonNegative[i] = isNonNegative(a.d_fun);
    constantWeight[i] =
        isLinearWeight((a.d_origin.isNull() ? a.d_fun : a.d_origin)[1]);
    for (const Node& t :
         getParameters(a.d_origin.isNull() ? a.d_fun : a.d_origin))
    {
      addToSignature(t, signature[i]);
    }
    Node v = m->getValue(a.d_val);
    if (!v.isConst() || !ee->hasTerm(a.d_bag))
    {
      d_incomplete = true;
      return;
    }
    u[i] = v.getConst<Rational>();
    uroot[i] = u[i];
    if (!a.d_origin.isNull())
    {
      Node vr = m->getValue(a.d_root);
      if (!vr.isConst())
      {
        d_incomplete = true;
        return;
      }
      uroot[i] = vr.getConst<Rational>();
    }
    reps[i] = ee->getRepresentative(a.d_bag);
    const BagModel& bm = getBagModel(m, a.d_bag);
    pool.insert(bm.d_terms.begin(), bm.d_terms.end());
  }
  // own[j][i] is what the j-th element adds to the i-th sum. If the i-th sum
  // is what is left of a sum s after known elements were taken out, then
  // whole[j][i] is what the j-th element adds to s.
  std::vector<std::vector<Rational>> own;
  std::vector<std::vector<Rational>> whole;
  std::vector<Rational> expected(n);
  for (const std::pair<const Node, Node>& p : pool)
  {
    own.emplace_back(n);
    whole.emplace_back(n);
    for (size_t i = 0; i < n; i++)
    {
      const Agg& a = d_aggInfo[d_active[sums[i]]];
      const BagModel& bm = getBagModel(m, a.d_bag);
      std::map<Node, Rational>::const_iterator itc = bm.d_counts.find(p.first);
      if (itc == bm.d_counts.end())
      {
        continue;
      }
      Node wv = m->getValue(apply(a.d_fun, p.second));
      Node ov = wv;
      if (!a.d_origin.isNull())
      {
        ov = m->getValue(apply(a.d_origin, p.second));
      }
      if (!wv.isConst() || !ov.isConst())
      {
        d_incomplete = true;
        return;
      }
      own.back()[i] = wv.getConst<Rational>() * itc->second;
      whole.back()[i] = ov.getConst<Rational>() * itc->second;
      expected[i] += own.back()[i];
    }
  }
  // Take the elements that add to a sum out of it, if this is linear. What
  // is left of the sum is checked in the next last call.
  std::vector<size_t> wrong;
  size_t numSent = 0;
  for (size_t i = 0; i < n; i++)
  {
    const Agg& a = d_aggInfo[d_active[sums[i]]];
    Node root = a.d_origin.isNull() ? a.d_val : a.d_root;
    const BagModel& bm = getBagModel(m, a.d_bag);
    bool peeled = false;
    size_t j = 0;
    for (const std::pair<const Node, Node>& p : pool)
    {
      if (!own[j++][i].isZero())
      {
        const Node& e = bm.d_terms.find(p.first)->second;
        Node cur =
            d_peel[root].d_rests.empty() ? root : d_peel[root].d_rests.back();
        if ((isLinearWeight(apply(d_aggInfo[cur].d_fun, e)) || isSet(a.d_bag))
            && peel(root, e))
        {
          peeled = true;
        }
      }
    }
    if (peeled)
    {
      numSent++;
    }
    else if (u[i] != expected[i])
    {
      wrong.push_back(i);
    }
  }
  if (wrong.empty())
  {
    return;
  }
  if (TraceIsOn("bags-fold-round"))
  {
    Trace("bags-fold-round") << "FoldSolver: " << n << " sums over " << tn
                             << ", " << pool.size() << " elements, wrong:";
    for (size_t i : wrong)
    {
      Trace("bags-fold-round")
          << " " << d_active[sums[i]] << "=" << u[i] << "/" << expected[i];
    }
    Trace("bags-fold-round") << std::endl;
    for (size_t i : wrong)
    {
      const Agg& a = d_aggInfo[d_active[sums[i]]];
      Trace("bags-fold-wrong")
          << "  wrong " << a.d_val << " (root value " << uroot[i]
          << ") : " << (a.d_origin.isNull() ? a.d_fun : a.d_origin) << " over "
          << a.d_bag << std::endl;
    }
  }
  // A combination of sums that the model makes negative, although no known
  // element makes it negative. Such a combination gives a nonzero
  // coefficient to a sum that differs from the model. A combination of one
  // sum asks for one more element of its bag.
  auto isCandidate = [&](const std::vector<size_t>& idx,
                         const std::vector<Rational>& coeffs) {
    // A combination of two or three sums is stated for the sums themselves,
    // not for what is left of them: it then holds however many elements are
    // taken out later.
    Rational lu;
    for (size_t k = 0, nk = idx.size(); k < nk; k++)
    {
      lu += coeffs[k] * (idx.size() == 1 ? u[idx[k]] : uroot[idx[k]]);
    }
    if (lu.sgn() >= 0)
    {
      return false;
    }
    if (idx.size() > 1)
    {
      // if no weight is negative, a combination with no positive coefficient
      // only says that some sum has one more element
      bool mixed = false;
      for (size_t k = 0, nk = idx.size(); k < nk; k++)
      {
        mixed = mixed || coeffs[k].sgn() > 0 || !nonNegative[idx[k]];
      }
      if (!mixed)
      {
        return false;
      }
    }
    const std::vector<std::vector<Rational>>& rows =
        idx.size() == 1 ? own : whole;
    for (const std::vector<Rational>& row : rows)
    {
      Rational ls;
      for (size_t k = 0, nk = idx.size(); k < nk; k++)
      {
        ls += coeffs[k] * row[idx[k]];
      }
      if (ls.sgn() < 0)
      {
        return false;
      }
    }
    return true;
  };
  const Rational one(1);
  const Rational minusOne(-1);
  // Scale v to integers with no common factor. Returns false if v is zero.
  auto normalize = [](std::vector<Rational>& v) {
    Integer den(1);
    for (const Rational& r : v)
    {
      den = den.lcm(r.getDenominator());
    }
    Integer num(0);
    for (Rational& r : v)
    {
      r = r * Rational(den);
      num = num.gcd(r.getNumerator().abs());
    }
    if (num.isZero())
    {
      return false;
    }
    for (Rational& r : v)
    {
      r = r / Rational(num);
    }
    return true;
  };
  // The coefficients to try for the sums idx. For two or three sums, they
  // are those that make some known element, or two, add nothing to the
  // combination: an inequality that holds for every element and is as strong
  // as possible is of this form.
  auto coefficients = [&](const std::vector<size_t>& idx) {
    std::vector<std::vector<Rational>> ret;
    size_t d = idx.size();
    auto add = [&](const std::vector<Rational>& c) {
      for (const Rational& r : c)
      {
        if (r.isZero())
        {
          // a combination of fewer sums
          return;
        }
      }
      if (std::find(ret.begin(), ret.end(), c) == ret.end())
      {
        ret.push_back(c);
      }
    };
    if (d > 1)
    {
      // what the known elements add to the sums idx, up to scaling
      std::vector<std::vector<Rational>> dirs;
      for (const std::vector<Rational>& row : whole)
      {
        std::vector<Rational> p(d);
        for (size_t k = 0; k < d; k++)
        {
          p[k] = row[idx[k]];
        }
        if (normalize(p)
            && std::find(dirs.begin(), dirs.end(), p) == dirs.end())
        {
          dirs.push_back(p);
          if (dirs.size() >= s_maxDirections)
          {
            break;
          }
        }
      }
      std::vector<std::vector<Rational>> normals;
      if (d == 2)
      {
        for (const std::vector<Rational>& p : dirs)
        {
          normals.push_back({-p[1], p[0]});
        }
      }
      else if (d == 3)
      {
        for (size_t a = 0, nd = dirs.size(); a < nd; a++)
        {
          for (size_t b = a + 1; b < nd; b++)
          {
            const std::vector<Rational>& p = dirs[a];
            const std::vector<Rational>& q = dirs[b];
            normals.push_back({p[1] * q[2] - p[2] * q[1],
                               p[2] * q[0] - p[0] * q[2],
                               p[0] * q[1] - p[1] * q[0]});
          }
        }
      }
      for (std::vector<Rational>& c : normals)
      {
        if (normalize(c))
        {
          add(c);
          for (Rational& r : c)
          {
            r = -r;
          }
          add(c);
        }
      }
    }
    if (d == 1)
    {
      add({minusOne});
      add({one});
    }
    return ret;
  };
  // Sums are combined if their weights have a parameter in common, such as
  // the element y of (bag.count y (bag.map f A)), or have no parameter.
  auto related = [&](size_t i, size_t j) {
    if (constantWeight[i] != constantWeight[j])
    {
      // What an element adds to a sum of values and to a count are in a
      // ratio that depends on the element: the coefficients it suggests do
      // not hold for other elements.
      return false;
    }
    if (signature[i].empty() || signature[j].empty())
    {
      // a sum with no parameter, as that of bag.card, is related to the
      // other sums over its bag
      return (signature[i].empty() && signature[j].empty())
             || reps[i] == reps[j];
    }
    for (const Node& t : signature[i])
    {
      if (signature[j].find(t) != signature[j].end())
      {
        return true;
      }
    }
    return false;
  };
  // Send the first combination of the sums idx that is a candidate.
  auto tryCombination = [&](const std::vector<size_t>& idx) {
    for (const std::vector<Rational>& c : coefficients(idx))
    {
      if (!isCandidate(idx, c))
      {
        continue;
      }
      std::vector<size_t> aggs;
      for (size_t i : idx)
      {
        aggs.push_back(sums[i]);
      }
      if (sendWitnessLemma(aggs, c))
      {
        return true;
      }
    }
    return false;
  };
  size_t numWitness = 0;
  // the sums that no combination repairs: their bags need one more element
  std::vector<size_t> needElement;
  for (size_t i : wrong)
  {
    // does a known element add to the sum, and to what is left of it?
    bool hasElement = false;
    for (const std::vector<Rational>& row : whole)
    {
      hasElement = hasElement || !row[i].isZero();
    }
    bool exact = true;
    for (const std::vector<Rational>& row : own)
    {
      exact = exact && row[i].isZero();
    }
    // A sum of values is zero if a count over the same bag is zero, and each
    // element that adds to the sum adds to the count:
    //   (=> (= sum((ite (p x) 1 0), A) 0) (= sum((ite (p x) (g x) 0), A) 0))
    if (!constantWeight[i] && !uroot[i].isZero())
    {
      const Agg& a = d_aggInfo[d_active[sums[i]]];
      Node rootI = a.d_origin.isNull() ? a.d_val : a.d_root;
      // the conditions are compared with each term of the equality engine
      // replaced by the representative of its class
      std::vector<Node> eqsI;
      Node supportI = rewrite(canonize(
          getSupport(a.d_origin.isNull() ? a.d_fun : a.d_origin), eqsI));
      std::vector<Node> conjuncts;
      if (supportI.getKind() == Kind::AND)
      {
        conjuncts.insert(conjuncts.end(), supportI.begin(), supportI.end());
      }
      else
      {
        conjuncts.push_back(supportI);
      }
      bool supported = false;
      for (size_t j = 0; j < n; j++)
      {
        if (j == i || !constantWeight[j] || !nonNegative[j]
            || reps[j] != reps[i] || !uroot[j].isZero())
        {
          continue;
        }
        const Agg& b = d_aggInfo[d_active[sums[j]]];
        Node rootJ = b.d_origin.isNull() ? b.d_val : b.d_root;
        std::vector<Node> premises = eqsI;
        Node supportJ = rewrite(canonize(
            getSupport(b.d_origin.isNull() ? b.d_fun : b.d_origin), premises));
        // the condition of the sum implies that of the count
        bool implied = true;
        if (supportJ.getKind() == Kind::AND)
        {
          for (const Node& c : supportJ)
          {
            implied = implied
                      && std::find(conjuncts.begin(), conjuncts.end(), c)
                             != conjuncts.end();
          }
        }
        else
        {
          implied = std::find(conjuncts.begin(), conjuncts.end(), supportJ)
                    != conjuncts.end();
        }
        if (!implied)
        {
          continue;
        }
        Node zeroI =
            NodeManager::mkConstRealOrInt(rootI.getType(), Rational(0));
        Node zeroJ =
            NodeManager::mkConstRealOrInt(rootJ.getType(), Rational(0));
        premises.push_back(rootJ.eqNode(zeroJ));
        Node premise = nodeManager()->mkAnd(premises);
        Node isZero = rootI.eqNode(zeroI);
        supported = sendLemma(premise, isZero, InferenceId::BAGS_FOLD_SUPPORT)
                    || supported;
      }
      if (supported)
      {
        numSent++;
        continue;
      }
    }
    // Witness lemmas are guesses, so only a few are sent in one last call.
    // Taking known elements out of a sum is not a guess.
    bool guess = numWitness < options().bags.bagsFoldWitnessLimit;
    bool found = false;
    // Two sums, those over the same bag first. The coefficients come from
    // the known elements of the sum, so there must be one.
    for (size_t pass = 0; guess && hasElement && pass < 2 && !found; pass++)
    {
      for (size_t j = 0; j < n && !found; j++)
      {
        if (j != i && (reps[j] == reps[i]) == (pass == 0) && related(i, j))
        {
          found = tryCombination({i, j});
        }
      }
    }
    // three sums over the same bag
    for (size_t j = 0; guess && hasElement && j < n && !found; j++)
    {
      if (j == i || reps[j] != reps[i] || !related(i, j))
      {
        continue;
      }
      for (size_t k = j + 1; k < n && !found; k++)
      {
        if (k != i && reps[k] == reps[i] && related(i, k))
        {
          found = tryCombination({i, j, k});
        }
      }
    }
    if (found)
    {
      numWitness++;
      numSent++;
      continue;
    }
    if (!exact)
    {
      // Take the elements that add to the sum out of it, for their
      // multiplicities in the model.
      const Agg& a = d_aggInfo[d_active[sums[i]]];
      Node root = a.d_origin.isNull() ? a.d_val : a.d_root;
      const BagModel& bm = getBagModel(m, a.d_bag);
      size_t j = 0;
      for (const std::pair<const Node, Node>& p : pool)
      {
        if (!own[j++][i].isZero())
        {
          peel(root, bm.d_terms.find(p.first)->second);
        }
      }
      for (const Node& lemma : getMissingPeels(m, root, true))
      {
        found = sendLemma(Node::null(), lemma, InferenceId::BAGS_FOLD_PEEL)
                || found;
      }
      d_missingPeels.erase(sums[i]);
      if (found)
      {
        numSent++;
      }
      continue;
    }
    // The known elements are taken out of the sum, and it needs more than
    // they add to it. Before a new element is asked for, try the known
    // elements that add nothing to the sum in the model, but could.
    if (options().bags.bagsFoldReuse && (u[i] > expected[i] || !nonNegative[i])
        && sendReuseSplits(m, sums[i]))
    {
      d_reused = true;
      numSent++;
      continue;
    }
    needElement.push_back(i);
  }
  // One sum: its bag has one more element. No new element is asked for in a
  // last call that tries a known one.
  for (size_t i : needElement)
  {
    if (!d_reused && numWitness < options().bags.bagsFoldWitnessLimit
        && tryCombination({i}))
    {
      numWitness++;
      numSent++;
    }
  }
  if (d_reused)
  {
    return;
  }
  if (numSent == 0)
  {
    d_incomplete = true;
  }
}

bool FoldSolver::isKnownFalse(const Node& cond)
{
  Kind k = cond.getKind();
  if (k == Kind::AND)
  {
    for (const Node& c : cond)
    {
      if (isKnownFalse(c))
      {
        return true;
      }
    }
    return false;
  }
  if (k == Kind::OR)
  {
    for (const Node& c : cond)
    {
      if (!isKnownFalse(c))
      {
        return false;
      }
    }
    return true;
  }
  bool pol = k != Kind::NOT;
  Node atom = pol ? cond : cond[0];
  bool value;
  if (d_state.getValuation().hasSatValue(atom, value))
  {
    return value != pol;
  }
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  if (atom.getKind() == Kind::EQUAL && ee->hasTerm(atom[0])
      && ee->hasTerm(atom[1]))
  {
    return pol ? ee->areDisequal(atom[0], atom[1], false)
               : ee->areEqual(atom[0], atom[1]);
  }
  return false;
}

bool FoldSolver::sendReuseSplits(TheoryModel* m, size_t i)
{
  NodeManager* nm = nodeManager();
  const Agg& a = d_aggInfo[d_active[i]];
  Node root = a.d_origin.isNull() ? a.d_val : a.d_root;
  Node w = a.d_origin.isNull() ? a.d_fun : a.d_origin;
  const BagModel& bm = getBagModel(m, a.d_bag);
  std::unordered_map<Node, Peel>::iterator itp = d_peel.find(root);
  size_t numSent = 0;
  for (const std::pair<const Node, Node>& p : bm.d_terms)
  {
    const Node& e = p.second;
    if (itp != d_peel.end()
        && itp->second.d_known.find(e) != itp->second.d_known.end())
    {
      // already taken out of the sum
      continue;
    }
    Node we = apply(w, e);
    Node wv = m->getValue(we);
    if (!wv.isConst() || !wv.getConst<Rational>().isZero())
    {
      continue;
    }
    // the condition under which e adds to the sum: a path of ite terms
    // leads to a value, and the value is not zero
    std::map<Node, std::vector<Node>> leaves;
    std::vector<Node> path;
    getLeaves(we, path, leaves);
    std::vector<Node> conds;
    Node zero = NodeManager::mkConstRealOrInt(we.getType(), Rational(0));
    for (const std::pair<const Node, std::vector<Node>>& l : leaves)
    {
      Node reached = nm->mkOr(l.second);
      if (!l.first.isConst())
      {
        Node nonZero = isNonNegative(l.first)
                           ? nm->mkNode(Kind::GT, l.first, zero)
                           : l.first.eqNode(zero).notNode();
        reached = nm->mkNode(Kind::AND, reached, nonZero);
      }
      conds.push_back(reached);
    }
    Node cond = rewrite(nm->mkOr(conds));
    if (cond.isConst() || isKnownFalse(cond))
    {
      continue;
    }
    if (sendLemma(Node::null(),
                  nm->mkNode(Kind::OR, cond, cond.notNode()),
                  InferenceId::BAGS_FOLD_REUSE))
    {
      d_im.addPendingPhaseRequirement(cond, true);
      numSent++;
      if (numSent >= s_maxReuse)
      {
        break;
      }
    }
  }
  return numSent > 0;
}

bool FoldSolver::sendWitnessLemma(const std::vector<size_t>& sums,
                                  const std::vector<Rational>& coeffs)
{
  NodeManager* nm = nodeManager();
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  Assert(!sums.empty() && sums.size() == coeffs.size());
  // The sums of the combination. One sum is what is left after its known
  // elements, so that the witness is another element. Several sums are the
  // sums themselves.
  std::vector<Node> vals;
  std::vector<Node> roots;
  for (size_t i : sums)
  {
    const Agg& a = d_aggInfo[d_active[i]];
    roots.push_back(a.d_origin.isNull() ? a.d_val : a.d_root);
    vals.push_back(sums.size() == 1 ? a.d_val : roots.back());
  }
  // a copy, since d_aggInfo grows below
  Agg first = d_aggInfo[vals[0]];
  TypeNode accType = first.d_val.getType();
  Node zero = NodeManager::mkConstRealOrInt(accType, Rational(0));
  std::vector<Node> terms;
  bool sameBag = true;
  for (size_t j = 0, nj = vals.size(); j < nj; j++)
  {
    const Agg& a = d_aggInfo[vals[j]];
    sameBag = sameBag && ee->areEqual(a.d_bag, first.d_bag);
    Node c = NodeManager::mkConstRealOrInt(accType, coeffs[j]);
    terms.push_back(nm->mkNode(Kind::MULT, c, vals[j]));
  }
  Node comb = terms.size() == 1 ? terms[0] : nm->mkNode(Kind::ADD, terms);
  Node negative = rewrite(nm->mkNode(Kind::LT, comb, zero));
  // the witness
  SkolemManager* sm = nm->getSkolemManager();
  Node k = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_WITNESS,
                                {negative, first.d_bag});
  std::vector<Node> conclusions;
  std::vector<Node> kterms;
  std::vector<bool> linear;
  for (size_t j = 0, nj = vals.size(); j < nj; j++)
  {
    const Agg& a = d_aggInfo[vals[j]];
    Node count = sameBag ? d_one : nm->mkNode(Kind::BAG_COUNT, k, a.d_bag);
    Node wk = apply(a.d_fun, k);
    linear.push_back(isLinearWeight(wk) || isSet(a.d_bag));
    Node c = NodeManager::mkConstRealOrInt(accType, coeffs[j]);
    kterms.push_back(nm->mkNode(Kind::MULT, c, mkContribution(wk, count)));
  }
  if (sameBag)
  {
    // the multiplicity of k is a common factor of its contributions
    Node count = nm->mkNode(Kind::BAG_COUNT, k, first.d_bag);
    conclusions.push_back(nm->mkNode(Kind::GEQ, count, d_one));
  }
  Node kcomb = kterms.size() == 1 ? kterms[0] : nm->mkNode(Kind::ADD, kterms);
  conclusions.push_back(nm->mkNode(Kind::LT, kcomb, zero));
  if (!sendLemma(
          negative, nm->mkAnd(conclusions), InferenceId::BAGS_FOLD_WITNESS))
  {
    return false;
  }
  // the witness is an element of the bags of the sums: take it out of them
  for (size_t j = 0, nj = roots.size(); j < nj; j++)
  {
    if (linear[j])
    {
      peel(roots[j], k);
    }
  }
  return true;
}

void FoldSolver::checkFolds(TheoryModel* m, const std::vector<size_t>& folds)
{
  NodeManager* nm = nodeManager();
  SkolemManager* sm = nm->getSkolemManager();
  eq::EqualityEngine* ee = d_state.getEqualityEngine();
  // the folds that differ from their value on the model's bag
  std::vector<size_t> wrong;
  std::vector<Node> values(folds.size());
  for (size_t i = 0, n = folds.size(); i < n; i++)
  {
    const Agg& a = d_aggInfo[d_active[folds[i]]];
    if (!ee->hasTerm(a.d_bag))
    {
      d_incomplete = true;
      continue;
    }
    const BagModel& bm = getBagModel(m, a.d_bag);
    values[i] = m->getValue(a.d_val);
    Node acc = m->getValue(a.d_init);
    Rational steps;
    for (const std::pair<const Node, Rational>& p : bm.d_counts)
    {
      steps += p.second;
    }
    if (steps > Rational(s_maxEvalSteps))
    {
      d_incomplete = true;
      continue;
    }
    for (const std::pair<const Node, Rational>& p : bm.d_counts)
    {
      Node x = bm.d_terms.find(p.first)->second;
      for (uint32_t j = 0, c = p.second.getNumerator().toUnsignedInt(); j < c;
           j++)
      {
        acc = m->getValue(apply(a.d_fun, x, acc));
      }
    }
    Trace("bags-fold-debug")
        << "FoldSolver: fold " << a.d_val << " over " << a.d_bag << " is "
        << values[i] << " in the model, its bag gives " << acc << std::endl;
    if (acc != values[i])
    {
      wrong.push_back(i);
    }
  }
  if (wrong.empty())
  {
    return;
  }
  Trace("bags-fold-round") << "FoldSolver: " << wrong.size() << " of "
                           << folds.size() << " folds are wrong" << std::endl;
  bool sent = false;
  for (size_t i : wrong)
  {
    const Agg& a = d_aggInfo[d_active[folds[i]]];
    const BagModel& bm = getBagModel(m, a.d_bag);
    // An element e of the bag can be taken as the last step of the fold:
    //   (=> (>= (bag.count e A) 1) (= (bag.fold f t A) (f e r)))
    // where r is the fold over A without one occurrence of e. This is sent
    // for the elements whose step changes the value the model gives the fold.
    size_t numSteps = 0;
    for (const std::pair<const Node, Node>& p : bm.d_terms)
    {
      if (numSteps >= s_maxStepLemmas)
      {
        break;
      }
      const Node& e = p.second;
      if (m->getValue(apply(a.d_fun, e, values[i])) == values[i])
      {
        continue;
      }
      Node count = nm->mkNode(Kind::BAG_COUNT, e, a.d_bag);
      // if the elements are combined by an operation such as min, combining
      // e with the fold does not change the fold
      Node r =
          a.d_combine.isNull()
              ? sm->mkSkolemFunction(SkolemId::BAGS_FOLD_REST, {a.d_val, e})
              : a.d_val;
      Node occurs = nm->mkNode(Kind::GEQ, count, d_one);
      Node step = a.d_val.eqNode(apply(a.d_fun, e, r));
      if (sendLemma(occurs, step, InferenceId::BAGS_FOLD_STEP))
      {
        numSteps++;
      }
    }
    if (numSteps > 0)
    {
      sent = true;
      continue;
    }
    // A fold that is not its initial value has a last step that changes it:
    //   (=> (not (= v t))
    //       (and (>= (bag.count k A) 1) (= v (f k r)) (not (= r v))))
    if (values[i] == m->getValue(a.d_init))
    {
      continue;
    }
    Node k = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_LAST, {a.d_val, a.d_bag});
    Node r = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_REST, {a.d_val, k});
    Node count = nm->mkNode(Kind::BAG_COUNT, k, a.d_bag);
    Node conclusion = nm->mkNode(Kind::AND,
                                 {nm->mkNode(Kind::GEQ, count, d_one),
                                  a.d_val.eqNode(apply(a.d_fun, k, r)),
                                  r.eqNode(a.d_val).notNode()});
    sent = sendLemma(a.d_val.eqNode(a.d_init).notNode(),
                     conclusion,
                     InferenceId::BAGS_FOLD_LAST)
           || sent;
  }
  if (sent)
  {
    return;
  }
  // Two folds with the same step and initial value over bags that the model
  // makes equal have different values: split on whether the bags are equal.
  for (size_t i : wrong)
  {
    const Agg& a = d_aggInfo[d_active[folds[i]]];
    const BagModel& bma = getBagModel(m, a.d_bag);
    Node initA = m->getValue(a.d_init);
    for (size_t j = 0, n = folds.size(); j < n; j++)
    {
      const Agg& b = d_aggInfo[d_active[folds[j]]];
      if (j == i || a.d_fun != b.d_fun || values[i] == values[j]
          || !ee->hasTerm(b.d_bag) || ee->areEqual(a.d_bag, b.d_bag)
          || ee->areDisequal(a.d_bag, b.d_bag, false))
      {
        continue;
      }
      Node initB = m->getValue(b.d_init);
      if (initA != initB)
      {
        continue;
      }
      const BagModel& bmb = getBagModel(m, b.d_bag);
      if (bma.d_counts != bmb.d_counts)
      {
        continue;
      }
      Node eq = rewrite(a.d_bag.eqNode(b.d_bag));
      Node split = nm->mkNode(Kind::OR, eq, eq.notNode());
      if (sendLemma(Node::null(), split, InferenceId::BAGS_FOLD_CONG_SPLIT))
      {
        d_im.addPendingPhaseRequirement(eq, true);
        sent = true;
      }
      // equal bags and initial values give equal folds
      Node same = nm->mkNode(Kind::AND, eq, a.d_init.eqNode(b.d_init));
      sendLemma(
          same, a.d_val.eqNode(b.d_val), InferenceId::BAGS_FOLD_CONG_SPLIT);
    }
  }
  if (sent)
  {
    return;
  }
  for (size_t i : wrong)
  {
    const Agg& a = d_aggInfo[d_active[folds[i]]];
    sent = sendCloseSplit(a.d_bag, getBagModel(m, a.d_bag)) || sent;
  }
  if (!sent)
  {
    d_incomplete = true;
  }
}

bool FoldSolver::sendCloseSplit(const Node& bag, const BagModel& bm)
{
  NodeManager* nm = nodeManager();
  TypeNode bagType = bag.getType();
  // (bag.union_disjoint (bag x1 c1) ... (bag xn cn)), for the elements and
  // multiplicities of the model
  Node e = nm->mkConst(EmptyBag(bagType));
  bool first = true;
  for (const std::pair<const Node, Rational>& p : bm.d_counts)
  {
    Node x = bm.d_terms.find(p.first)->second;
    Node single = nm->mkNode(Kind::BAG_MAKE, x, nm->mkConstInt(p.second));
    e = first ? single : nm->mkNode(Kind::BAG_UNION_DISJOINT, single, e);
    first = false;
  }
  Node eq = rewrite(bag.eqNode(e));
  if (eq.isConst())
  {
    return false;
  }
  Node split = nm->mkNode(Kind::OR, eq, eq.notNode());
  if (!sendLemma(Node::null(), split, InferenceId::BAGS_FOLD_CLOSE))
  {
    return false;
  }
  d_im.addPendingPhaseRequirement(eq, true);
  return true;
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal
