/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Check that the function of each fold ignores the order of the elements.
 */

#include "theory/bags/fold_commutativity_checker.h"

#include <algorithm>
#include <sstream>
#include <unordered_set>
#include <vector>

#include "expr/aci_norm.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "options/options.h"
#include "options/smt_options.h"
#include "smt/env.h"
#include "smt/logic_exception.h"
#include "theory/datatypes/project_op.h"
#include "theory/datatypes/tuple_utils.h"
#include "theory/quantifiers/term_util.h"
#include "theory/rewriter.h"
#include "theory/smt_engine_subsolver.h"
#include "theory/trust_substitutions.h"
#include "theory/uf/function_const.h"
#include "util/result.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace bags {

namespace {

/** The time limit of the subsolver, in milliseconds */
const unsigned long s_subsolverTimeout = 5000;

/** The SMT-LIB name of the kind of a fold */
const char* foldName(Kind k)
{
  switch (k)
  {
    case Kind::BAG_FOLD: return "bag.fold";
    case Kind::SET_FOLD: return "set.fold";
    case Kind::TABLE_AGGREGATE: return "table.aggr";
    default: Assert(k == Kind::RELATION_AGGREGATE); return "rel.aggr";
  }
}

/**
 * @param rw The rewriter
 * @param ite A term (ite c u v)
 * @param r A variable
 * @return true if ite is the minimum or the maximum of g and r in a total
 * order: {u, v} = {g, r}, g does not contain r, and c compares g and r, e.g.
 * (ite (< x r) x r).
 */
bool isMinOrMax(Rewriter* rw, const Node& ite, const Node& r)
{
  Assert(ite.getKind() == Kind::ITE);
  Node g;
  if (ite[1] == r)
  {
    g = ite[2];
  }
  else if (ite[2] == r)
  {
    g = ite[1];
  }
  if (g.isNull() || expr::hasSubterm(g, r))
  {
    return false;
  }
  TypeNode type = r.getType();
  std::vector<Kind> comparisons;
  if (type.isRealOrInt())
  {
    comparisons = {Kind::LT, Kind::LEQ};
  }
  else if (type.isString())
  {
    comparisons = {Kind::STRING_LT, Kind::STRING_LEQ};
  }
  else if (type.isBitVector())
  {
    comparisons = {Kind::BITVECTOR_ULT,
                   Kind::BITVECTOR_ULE,
                   Kind::BITVECTOR_SLT,
                   Kind::BITVECTOR_SLE};
  }
  // c, or its negation, must be one of the comparisons of g and r. They are
  // compared in their normal forms, e.g. (< x r) and (>= r x) both rewrite to
  // (not (>= (+ x (* -1 r)) 0)).
  NodeManager* nm = r.getNodeManager();
  Node c = rw->rewrite(ite[0]);
  Node notC = rw->rewrite(ite[0].notNode());
  for (Kind k : comparisons)
  {
    for (const auto& [a, b] : {std::pair(g, r), std::pair(r, g)})
    {
      Node comparison = rw->rewrite(nm->mkNode(k, a, b));
      if (comparison == c || comparison == notC)
      {
        return true;
      }
    }
  }
  return false;
}

/**
 * @param rw The rewriter
 * @param x The element variable of a function
 * @param r The accumulator variable of the function
 * @param body The body of the function
 * @return true if the function ignores the order of the elements for one of
 * the syntactic reasons in FoldCommutativityChecker
 */
bool isOrderIndependentForm(Rewriter* rw,
                            const Node& x,
                            const Node& r,
                            const Node& body)
{
  if (!expr::hasSubterm(body, x))
  {
    // (f x r) is (g r) for some g
    return true;
  }
  Kind k = body.getKind();
  if (quantifiers::TermUtil::isAssoc(k) && quantifiers::TermUtil::isComm(k)
      && std::count(body.begin(), body.end(), r) == 1
      && std::all_of(body.begin(), body.end(), [&r](const Node& c) {
           return c == r || !expr::hasSubterm(c, r);
         }))
  {
    // (f x r) is (op g r) for an associative and commutative op, where g
    // does not contain r
    return true;
  }
  return k == Kind::ITE && isMinOrMax(rw, body, r);
}

}  // namespace

FoldCommutativityChecker::FoldCommutativityChecker(Env& env) : EnvObj(env) {}

void FoldCommutativityChecker::check(const Node& n)
{
  std::unordered_set<TNode> visited;
  std::vector<TNode> toVisit{n};
  while (!toVisit.empty())
  {
    TNode cur = toVisit.back();
    toVisit.pop_back();
    if (!visited.insert(cur).second)
    {
      continue;
    }
    Kind k = cur.getKind();
    if (k == Kind::BAG_FOLD || k == Kind::SET_FOLD || k == Kind::TABLE_AGGREGATE
        || k == Kind::RELATION_AGGREGATE)
    {
      checkFunction(cur);
    }
    toVisit.insert(toVisit.end(), cur.begin(), cur.end());
  }
}

void FoldCommutativityChecker::checkFunction(const Node& fold)
{
  NodeManager* nm = nodeManager();
  Kind k = fold.getKind();
  bool isAggregate =
      k == Kind::TABLE_AGGREGATE || k == Kind::RELATION_AGGREGATE;
  // expand a defined function, e.g. f after
  // (define-fun f ((x Int) (r Int)) Int (+ x r))
  Node f = d_env.getTopLevelSubstitutions().get().apply(fold[0]);
  Node key = isAggregate ? nm->mkNode(Kind::SEXPR, f, fold.getOperator()) : f;
  if (d_checked.find(key) != d_checked.end())
  {
    return;
  }
  const char* name = foldName(k);
  std::stringstream requirement;
  requirement << name << " combines the elements in an unspecified order, so "
              << "its function f must not depend on it: (f x (f y r)) = "
                 "(f y (f x r)) for all x, y and r";
  if (isAggregate)
  {
    requirement << " of the same group";
  }
  // A constant function, e.g. (lambda ((x Int) (r Int)) 0), is not a LAMBDA
  // node, but it is converted to one.
  Node lambda = uf::FunctionConst::toLambda(f);
  if (lambda.isNull() || lambda[0].getNumChildren() != 2)
  {
    std::stringstream ss;
    ss << "The function " << fold[0] << " of " << name
       << " must be a lambda, so that cvc5 can check it. " << requirement.str()
       << ".";
    throw LogicException(ss.str());
  }
  // The variables of an enclosing quantifier become constants, so that the
  // subsolver accepts them.
  std::unordered_set<Node> fvSet;
  expr::getFreeVariables(lambda, fvSet);
  if (!fvSet.empty())
  {
    std::vector<Node> fvs(fvSet.begin(), fvSet.end());
    std::sort(fvs.begin(), fvs.end());
    std::vector<Node> constants;
    for (const Node& v : fvs)
    {
      constants.push_back(NodeManager::mkDummySkolem("v", v.getType()));
    }
    lambda = lambda.substitute(
        fvs.begin(), fvs.end(), constants.begin(), constants.end());
  }
  Rewriter* rw = d_env.getRewriter();
  if (isOrderIndependentForm(rw, lambda[0][0], lambda[0][1], lambda[1]))
  {
    d_checked.insert(key);
    return;
  }
  // The elements x and y. For an aggregate, they agree on the grouped
  // columns.
  TypeNode elementType = lambda[0][0].getType();
  std::vector<Node> vars;
  Node x;
  Node y;
  if (isAggregate)
  {
    const std::vector<uint32_t>& indices =
        fold.getOperator().getConst<ProjectOp>().getIndices();
    std::vector<TypeNode> types = elementType.getTupleTypes();
    std::vector<Node> xs;
    std::vector<Node> ys;
    for (size_t i = 0, size = types.size(); i < size; i++)
    {
      Node xi = NodeManager::mkDummySkolem("x", types[i]);
      vars.push_back(xi);
      xs.push_back(xi);
      if (std::find(indices.begin(), indices.end(), i) != indices.end())
      {
        ys.push_back(xi);
      }
      else
      {
        Node yi = NodeManager::mkDummySkolem("y", types[i]);
        vars.push_back(yi);
        ys.push_back(yi);
      }
    }
    x = datatypes::TupleUtils::constructTupleFromElements(
        elementType, xs, 0, xs.size() - 1);
    y = datatypes::TupleUtils::constructTupleFromElements(
        elementType, ys, 0, ys.size() - 1);
  }
  else
  {
    x = NodeManager::mkDummySkolem("x", elementType);
    y = NodeManager::mkDummySkolem("y", elementType);
    vars.push_back(x);
    vars.push_back(y);
  }
  Node r = NodeManager::mkDummySkolem("r", lambda[0][1].getType());
  vars.push_back(r);
  Node fyr = nm->mkNode(Kind::APPLY_UF, {lambda, y, r});
  Node fxr = nm->mkNode(Kind::APPLY_UF, {lambda, x, r});
  Node fxfy = rw->rewrite(nm->mkNode(Kind::APPLY_UF, {lambda, x, fyr}));
  Node fyfx = rw->rewrite(nm->mkNode(Kind::APPLY_UF, {lambda, y, fxr}));
  // the rewriter does not sort the arguments of every commutative operator,
  // e.g. of and, which isACINorm does
  if (fxfy == fyfx || expr::isACINorm(fxfy, fyfx))
  {
    d_checked.insert(key);
    return;
  }
  Options subOptions;
  subOptions.copyValues(options());
  // for the values of x, y and r in the error message
  subOptions.write_smt().produceModels = true;
  SubsolverSetupInfo ssi(d_env, subOptions);
  std::vector<Node> values;
  Node query = fxfy.eqNode(fyfx).notNode();
  Result result =
      checkWithSubsolver(query, vars, values, ssi, true, s_subsolverTimeout);
  if (result.getStatus() == Result::Status::UNSAT)
  {
    d_checked.insert(key);
    return;
  }
  std::stringstream ss;
  ss << "The function " << fold[0] << " of " << name;
  if (result.getStatus() == Result::Status::SAT)
  {
    Node xValue = rw->rewrite(
        x.substitute(vars.begin(), vars.end(), values.begin(), values.end()));
    Node yValue = rw->rewrite(
        y.substitute(vars.begin(), vars.end(), values.begin(), values.end()));
    Node rValue = rw->rewrite(
        r.substitute(vars.begin(), vars.end(), values.begin(), values.end()));
    ss << " depends on the order of the elements, e.g. for x = " << xValue
       << ", y = " << yValue << " and r = " << rValue << ". ";
  }
  else
  {
    ss << " is not shown to ignore the order of the elements ("
       << result.getStatus() << "). ";
  }
  ss << requirement.str() << ".";
  throw LogicException(ss.str());
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal
