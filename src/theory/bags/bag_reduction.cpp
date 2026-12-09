/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * bag reduction.
 */

#include "theory/bags/bag_reduction.h"

#include "expr/bound_var_manager.h"
#include "expr/emptybag.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "theory/datatypes/project_op.h"
#include "theory/datatypes/tuple_utils.h"
#include "theory/quantifiers/fmf/bounded_integers.h"
#include "util/rational.h"

using namespace cvc5::internal;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace bags {

BagReduction::BagReduction() {}

BagReduction::~BagReduction() {}

Node BagReduction::reduceFoldOperator(Node node, std::vector<Node>& asserts)
{
  Assert(node.getKind() == Kind::BAG_FOLD);
  NodeManager* nm = node.getNodeManager();
  SkolemManager* sm = nm->getSkolemManager();
  Node f = node[0];
  Node t = node[1];
  Node A = node[2];
  Node zero = nm->mkConstInt(Rational(0));
  Node one = nm->mkConstInt(Rational(1));
  // skolem functions
  Node n = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_CARD, A);
  Node elements = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_ELEMENTS, A);
  Node unionDisjoint =
      sm->mkSkolemFunction(SkolemId::BAGS_FOLD_UNION_DISJOINT, A);
  Node combine = sm->mkSkolemFunction(SkolemId::BAGS_FOLD_COMBINE, {f, t, A});

  BoundVarManager* bvm = nm->getBoundVarManager();
  Node i = bvm->mkBoundVar(
      BoundVarId::BAGS_FIRST_INDEX, node, "i", nm->integerType());
  Node iList = nm->mkNode(Kind::BOUND_VAR_LIST, i);
  Node iMinusOne = nm->mkNode(Kind::SUB, i, one);
  Node elements_i = nm->mkNode(Kind::APPLY_UF, elements, i);
  Node combine_0 = nm->mkNode(Kind::APPLY_UF, combine, zero);
  Node combine_iMinusOne = nm->mkNode(Kind::APPLY_UF, combine, iMinusOne);
  Node combine_i = nm->mkNode(Kind::APPLY_UF, combine, i);
  Node combine_n = nm->mkNode(Kind::APPLY_UF, combine, n);
  Node unionDisjoint_0 = nm->mkNode(Kind::APPLY_UF, unionDisjoint, zero);
  Node unionDisjoint_iMinusOne =
      nm->mkNode(Kind::APPLY_UF, unionDisjoint, iMinusOne);
  Node unionDisjoint_i = nm->mkNode(Kind::APPLY_UF, unionDisjoint, i);
  Node unionDisjoint_n = nm->mkNode(Kind::APPLY_UF, unionDisjoint, n);
  Node combine_0_equal = combine_0.eqNode(t);
  Node combine_i_equal = combine_i.eqNode(
      nm->mkNode(Kind::APPLY_UF, f, elements_i, combine_iMinusOne));
  Node unionDisjoint_0_equal =
      unionDisjoint_0.eqNode(nm->mkConst(EmptyBag(A.getType())));
  Node singleton = nm->mkNode(Kind::BAG_MAKE, elements_i, one);

  Node unionDisjoint_i_equal = unionDisjoint_i.eqNode(
      nm->mkNode(Kind::BAG_UNION_DISJOINT, singleton, unionDisjoint_iMinusOne));
  Node interval_i = nm->mkNode(
      Kind::AND, {nm->mkNode(Kind::GEQ, i, one), nm->mkNode(Kind::LEQ, i, n)});

  Node body_i =
      nm->mkNode(Kind::IMPLIES,
                 interval_i,
                 nm->mkNode(Kind::AND, combine_i_equal, unionDisjoint_i_equal));
  Node forAll_i =
      quantifiers::BoundedIntegers::mkBoundedForall(nm, iList, body_i);
  Node nonNegative = nm->mkNode(Kind::GEQ, n, zero);
  Node unionDisjoint_n_equal = A.eqNode(unionDisjoint_n);
  asserts.push_back(forAll_i);
  asserts.push_back(combine_0_equal);
  asserts.push_back(unionDisjoint_0_equal);
  asserts.push_back(unionDisjoint_n_equal);
  asserts.push_back(nonNegative);
  return combine_n;
}

Node BagReduction::reduceCardToFold(Node node)
{
  Assert(node.getKind() == Kind::BAG_CARD);
  NodeManager* nm = node.getNodeManager();
  BoundVarManager* bvm = nm->getBoundVarManager();
  Node A = node[0];
  TypeNode elementType = A.getType().getBagElementType();
  // the variables are determined by node
  Node x =
      bvm->mkBoundVar(BoundVarId::BAGS_FIRST_INDEX, node, "x", elementType);
  Node r = bvm->mkBoundVar(
      BoundVarId::BAGS_SECOND_INDEX, node, "r", nm->integerType());
  Node one = nm->mkConstInt(Rational(1));
  Node zero = nm->mkConstInt(Rational(0));
  Node step = nm->mkNode(Kind::LAMBDA,
                         nm->mkNode(Kind::BOUND_VAR_LIST, x, r),
                         nm->mkNode(Kind::ADD, r, one));
  return nm->mkNode(Kind::BAG_FOLD, step, zero, A);
}

Node BagReduction::reduceCardOperator(Node node, std::vector<Node>& asserts)
{
  Assert(node.getKind() == Kind::BAG_CARD);
  NodeManager* nm = node.getNodeManager();
  SkolemManager* sm = nm->getSkolemManager();
  Node A = node[0];
  Node zero = nm->mkConstInt(Rational(0));
  Node one = nm->mkConstInt(Rational(1));
  // types
  TypeNode bagType = A.getType();
  // skolem functions
  Node n = sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS_SIZE, A);
  Node elements = sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS, A);
  Node unionDisjoint =
      sm->mkSkolemFunction(SkolemId::BAGS_DISTINCT_ELEMENTS_UNION_DISJOINT, A);
  Node combine = sm->mkSkolemFunction(SkolemId::BAGS_CARD_COMBINE, A);

  BoundVarManager* bvm = nm->getBoundVarManager();
  Node i = bvm->mkBoundVar(
      BoundVarId::BAGS_FIRST_INDEX, node, "i", nm->integerType());
  Node j = bvm->mkBoundVar(
      BoundVarId::BAGS_SECOND_INDEX, node, "j", nm->integerType());
  Node iList = nm->mkNode(Kind::BOUND_VAR_LIST, i);
  Node jList = nm->mkNode(Kind::BOUND_VAR_LIST, j);
  Node iMinusOne = nm->mkNode(Kind::SUB, i, one);
  Node elements_i = nm->mkNode(Kind::APPLY_UF, elements, i);
  Node elements_j = nm->mkNode(Kind::APPLY_UF, elements, j);
  Node combine_0 = nm->mkNode(Kind::APPLY_UF, combine, zero);
  Node combine_iMinusOne = nm->mkNode(Kind::APPLY_UF, combine, iMinusOne);
  Node combine_i = nm->mkNode(Kind::APPLY_UF, combine, i);
  Node combine_n = nm->mkNode(Kind::APPLY_UF, combine, n);
  Node unionDisjoint_0 = nm->mkNode(Kind::APPLY_UF, unionDisjoint, zero);
  Node unionDisjoint_iMinusOne =
      nm->mkNode(Kind::APPLY_UF, unionDisjoint, iMinusOne);
  Node unionDisjoint_i = nm->mkNode(Kind::APPLY_UF, unionDisjoint, i);
  Node unionDisjoint_n = nm->mkNode(Kind::APPLY_UF, unionDisjoint, n);
  Node combine_0_equal = combine_0.eqNode(zero);
  Node elements_i_multiplicity = nm->mkNode(Kind::BAG_COUNT, elements_i, A);
  Node combine_i_equal = combine_i.eqNode(
      nm->mkNode(Kind::ADD, elements_i_multiplicity, combine_iMinusOne));
  Node unionDisjoint_0_equal =
      unionDisjoint_0.eqNode(nm->mkConst(EmptyBag(bagType)));
  Node bag = nm->mkNode(Kind::BAG_MAKE, elements_i, elements_i_multiplicity);

  Node unionDisjoint_i_equal = unionDisjoint_i.eqNode(
      nm->mkNode(Kind::BAG_UNION_DISJOINT, bag, unionDisjoint_iMinusOne));
  // 1 <= i <= n
  Node interval_i = nm->mkNode(
      Kind::AND, {nm->mkNode(Kind::GEQ, i, one), nm->mkNode(Kind::LEQ, i, n)});

  // i < j <= n
  Node interval_j = nm->mkNode(
      Kind::AND, {nm->mkNode(Kind::LT, i, j), nm->mkNode(Kind::LEQ, j, n)});
  // elements(i) != elements(j)
  Node elements_i_equals_elements_j =
      nm->mkNode(Kind::EQUAL, elements_i, elements_j);
  Node notEqual = nm->mkNode(Kind::EQUAL, elements_i, elements_j).negate();
  Node body_j = nm->mkNode(Kind::OR, interval_j.negate(), notEqual);
  Node forAll_j =
      quantifiers::BoundedIntegers::mkBoundedForall(nm, jList, body_j);
  Node body_i = nm->mkNode(
      Kind::IMPLIES,
      interval_i,
      nm->mkNode(Kind::AND, combine_i_equal, unionDisjoint_i_equal, forAll_j));
  Node forAll_i =
      quantifiers::BoundedIntegers::mkBoundedForall(nm, iList, body_i);
  Node nonNegative = nm->mkNode(Kind::GEQ, n, zero);
  Node unionDisjoint_n_equal = A.eqNode(unionDisjoint_n);
  asserts.push_back(forAll_i);
  asserts.push_back(combine_0_equal);
  asserts.push_back(unionDisjoint_0_equal);
  asserts.push_back(unionDisjoint_n_equal);
  asserts.push_back(nonNegative);
  return combine_n;
}

Node BagReduction::reduceAggregateOperator(Node node)
{
  Assert(node.getKind() == Kind::TABLE_AGGREGATE);
  NodeManager* nm = node.getNodeManager();
  BoundVarManager* bvm = nm->getBoundVarManager();
  Node function = node[0];
  TypeNode elementType = function.getType().getArgTypes()[0];
  Node initialValue = node[1];
  Node A = node[2];
  ProjectOp op = node.getOperator().getConst<ProjectOp>();

  Node groupOp = nm->mkConst(Kind::TABLE_GROUP_OP, op);
  Node group = nm->mkNode(Kind::TABLE_GROUP, {groupOp, A});

  Node bag = bvm->mkBoundVar(
      BoundVarId::BAGS_FIRST_INDEX, group, "bag", nm->mkBagType(elementType));
  Node foldList = nm->mkNode(Kind::BOUND_VAR_LIST, bag);
  Node foldBody = nm->mkNode(Kind::BAG_FOLD, function, initialValue, bag);

  Node fold = nm->mkNode(Kind::LAMBDA, foldList, foldBody);
  Node map = nm->mkNode(Kind::BAG_MAP, fold, group);
  return map;
}

Node BagReduction::reduceAggregateToMap(Node node)
{
  Assert(node.getKind() == Kind::TABLE_AGGREGATE);
  NodeManager* nm = node.getNodeManager();
  BoundVarManager* bvm = nm->getBoundVarManager();
  Node function = node[0];
  Node initialValue = node[1];
  Node A = node[2];
  TypeNode elementType = A.getType().getBagElementType();
  ProjectOp op = node.getOperator().getConst<ProjectOp>();
  const std::vector<uint32_t>& indices = op.getIndices();
  TypeNode keyType =
      datatypes::TupleUtils::getTupleProjectionType(indices, elementType);
  // the variables are determined by node
  Node key =
      bvm->mkBoundVar(BoundVarId::BAGS_FIRST_INDEX, node, "key", keyType);
  Node x =
      bvm->mkBoundVar(BoundVarId::BAGS_SECOND_INDEX, node, "x", elementType);
  Node keyOfX = datatypes::TupleUtils::getTupleProjection(indices, x);
  Node hasKey = nm->mkNode(
      Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, x), keyOfX.eqNode(key));
  Node rows = nm->mkNode(Kind::BAG_FILTER, hasKey, A);
  // The rows of a group agree with the key on the grouped columns. The
  // function reads these columns from the key, which shows that the result
  // of a group depends on them only through the key.
  if (function.getKind() == Kind::LAMBDA && function[0].getNumChildren() == 2)
  {
    Node row = function[0][0];
    std::vector<Node> columns;
    std::vector<Node> keyColumns;
    for (size_t i = 0, n = indices.size(); i < n; i++)
    {
      columns.push_back(
          datatypes::TupleUtils::nthElementOfTuple(row, indices[i]));
      keyColumns.push_back(datatypes::TupleUtils::nthElementOfTuple(key, i));
    }
    Node body = function[1].substitute(
        columns.begin(), columns.end(), keyColumns.begin(), keyColumns.end());
    function = nm->mkNode(Kind::LAMBDA, function[0], body);
  }
  Node fold = reduceGroupFold(node, function, initialValue, rows);
  Node foldOfKey =
      nm->mkNode(Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, key), fold);
  Node projectOp = nm->mkConst(Kind::TABLE_PROJECT_OP, op);
  Node keys = nm->mkNode(Kind::BAG_SETOF,
                         nm->mkNode(Kind::TABLE_PROJECT, projectOp, A));
  return nm->mkNode(Kind::BAG_MAP, foldOfKey, keys);
}

Node BagReduction::reduceGroupFold(Node node, Node f, Node t, Node rows)
{
  NodeManager* nm = node.getNodeManager();
  Node fold = nm->mkNode(Kind::BAG_FOLD, f, t, rows);
  TypeNode accType = t.getType();
  if (f.getKind() != Kind::LAMBDA || f[0].getNumChildren() != 2
      || !accType.isTuple() || f[1].getKind() != Kind::APPLY_CONSTRUCTOR)
  {
    return fold;
  }
  // The body is (tuple b_0 ... b_m). A group has at least one row, so a
  // component that depends neither on the row nor on the accumulator is the
  // value of that component for the group. A component that reads only its
  // own component of the accumulator is a fold by itself.
  BoundVarManager* bvm = nm->getBoundVarManager();
  Node x = f[0][0];
  Node y = f[0][1];
  std::vector<Node> components;
  components.push_back(f[1].getOperator());
  bool pulled = false;
  for (size_t i = 0, n = f[1].getNumChildren(); i < n; i++)
  {
    Node b = f[1][i];
    if (!expr::hasSubterm(b, x) && !expr::hasSubterm(b, y))
    {
      components.push_back(b);
      pulled = true;
      continue;
    }
    Node own = datatypes::TupleUtils::nthElementOfTuple(y, i);
    Node index = nm->mkConstInt(Rational(i));
    Node yi = bvm->mkBoundVar(BoundVarId::BAGS_TABLE_AGGR_COMPONENT,
                              nm->mkNode(Kind::SEXPR, node, index),
                              "y",
                              b.getType());
    Node bi = b.substitute(TNode(own), TNode(yi));
    if (expr::hasSubterm(bi, y))
    {
      // it reads another component of the accumulator
      return fold;
    }
    Node fi =
        nm->mkNode(Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, x, yi), bi);
    Node ti = datatypes::TupleUtils::nthElementOfTuple(t, i);
    components.push_back(nm->mkNode(Kind::BAG_FOLD, fi, ti, rows));
  }
  return pulled ? nm->mkNode(Kind::APPLY_CONSTRUCTOR, components) : fold;
}

Node BagReduction::reduceProjectOperator(Node n)
{
  Assert(n.getKind() == Kind::TABLE_PROJECT);
  NodeManager* nm = n.getNodeManager();
  Node A = n[0];
  TypeNode elementType = A.getType().getBagElementType();
  ProjectOp projectOp = n.getOperator().getConst<ProjectOp>();
  Node op = nm->mkConst(Kind::TUPLE_PROJECT_OP, projectOp);
  // The variable is determined by n, so that the reduction can be checked by
  // ProofRewriteRule::BAGS_TABLE_PROJECT_ELIM.
  Node t = nm->getBoundVarManager()->mkBoundVar(
      BoundVarId::BAGS_TABLE_PROJECT_ELEMENT, n, "t", elementType);
  Node projection = nm->mkNode(Kind::TUPLE_PROJECT, op, t);
  Node lambda =
      nm->mkNode(Kind::LAMBDA, nm->mkNode(Kind::BOUND_VAR_LIST, t), projection);
  Node setMap = nm->mkNode(Kind::BAG_MAP, lambda, A);
  return setMap;
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal
