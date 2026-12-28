/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Typing and cardinality rules for theory arithmetic.
 */

#include "theory/arith/theory_arith_type_rules.h"

#include <algorithm>

#include "util/iand.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace theory {
namespace arith {

bool isMaybeRealOrInt(const TypeNode& tn)
{
  return tn.isRealOrInt() || tn.isFullyAbstract();
}

bool isMaybeInteger(const TypeNode& tn)
{
  return tn.isInteger() || tn.isFullyAbstract();
}

TypeNode ArithConstantTypeRule::preComputeType(CVC5_UNUSED NodeManager* nm,
                                               CVC5_UNUSED TNode n)
{
  return TypeNode::null();
}
TypeNode ArithConstantTypeRule::computeType(NodeManager* nodeManager,
                                            TNode n,
                                            bool check,
                                            CVC5_UNUSED std::ostream* errOut)
{
  // we use different kinds for constant integers and reals
  if (n.getKind() == Kind::CONST_RATIONAL)
  {
    // constant rationals are always real type, even if their value is integral
    return nodeManager->realType();
  }
  Assert(n.getKind() == Kind::CONST_INTEGER);
  // constant integers should always have integral value
  if (check)
  {
    if (!n.getConst<Rational>().isIntegral())
    {
      throw TypeCheckingExceptionPrivate(
          n, "making an integer constant from a non-integral rational");
      return TypeNode::null();
    }
  }
  return nodeManager->integerType();
}

TypeNode ArithRealAlgebraicNumberOpTypeRule::preComputeType(NodeManager* nm,
                                                            CVC5_UNUSED TNode n)
{
  return nm->realType();
}
TypeNode ArithRealAlgebraicNumberOpTypeRule::computeType(
    NodeManager* nodeManager,
    CVC5_UNUSED TNode n,
    CVC5_UNUSED bool check,
    CVC5_UNUSED std::ostream* errOut)
{
  return nodeManager->realType();
}
TypeNode ArithRealAlgebraicNumberTypeRule::preComputeType(NodeManager* nm,
                                                          CVC5_UNUSED TNode n)
{
  return nm->realType();
}
TypeNode ArithRealAlgebraicNumberTypeRule::computeType(
    NodeManager* nodeManager,
    CVC5_UNUSED TNode n,
    CVC5_UNUSED bool check,
    CVC5_UNUSED std::ostream* errOut)
{
  return nodeManager->realType();
}

TypeNode ArithOperatorTypeRule::preComputeType(CVC5_UNUSED NodeManager* nm,
                                               CVC5_UNUSED TNode n)
{
  return TypeNode::null();
}
TypeNode ArithOperatorTypeRule::computeType(NodeManager* nodeManager,
                                            TNode n,
                                            bool check,
                                            std::ostream* errOut)
{
  TypeNode integerType = nodeManager->integerType();
  TypeNode realType = nodeManager->realType();
  TNode::iterator child_it = n.begin();
  TNode::iterator child_it_end = n.end();
  bool isAbstract = false;
  bool isInteger = true;
  Kind k = n.getKind();
  for (; child_it != child_it_end; ++child_it)
  {
    TypeNode childType = (*child_it).getTypeOrNull();
    if (childType.isAbstract())
    {
      isAbstract = true;
    }
    else if (!childType.isInteger())
    {
      isInteger = false;
      if (!check)
      {  // if we're not checking, nothing left to do
        break;
      }
    }
    if (check)
    {
      if (!isMaybeRealOrInt(childType))
      {
        if (errOut)
        {
          (*errOut) << "expecting an arithmetic subterm";
        }
        return TypeNode::null();
      }
      if (k == Kind::TO_REAL && !childType.isInteger())
      {
        if (errOut)
        {
          (*errOut) << "expecting an integer subterm";
        }
        return TypeNode::null();
      }
    }
  }
  switch (k)
  {
    case Kind::TO_REAL:
    case Kind::DIVISION:
    case Kind::DIVISION_TOTAL: return realType;
    case Kind::TO_INTEGER: return integerType;
    default:
    {
      if (isAbstract)
      {
        // fully abstract since Int and Real are incomparable
        // NOTE: could use an abstract real???
        return nodeManager->mkAbstractType(Kind::ABSTRACT_TYPE);
      }
      return isInteger ? integerType : realType;
    }
  }
}

TypeNode ArithRelationTypeRule::preComputeType(NodeManager* nm,
                                               CVC5_UNUSED TNode n)
{
  return nm->booleanType();
}
TypeNode ArithRelationTypeRule::computeType(NodeManager* nodeManager,
                                            TNode n,
                                            bool check,
                                            std::ostream* errOut)
{
  if (check)
  {
    Assert(n.getNumChildren() == 2);
    if (!isMaybeRealOrInt(n[0].getTypeOrNull())
        || !isMaybeRealOrInt(n[1].getTypeOrNull()))
    {
      if (errOut)
      {
        (*errOut) << "expecting an arithmetic subterm for arithmetic relation";
      }
      return TypeNode::null();
    }
  }
  return nodeManager->booleanType();
}

TypeNode RealNullaryOperatorTypeRule::preComputeType(
    CVC5_UNUSED NodeManager* nm, CVC5_UNUSED TNode n)
{
  return TypeNode::null();
}
TypeNode RealNullaryOperatorTypeRule::computeType(NodeManager* nodeManager,
                                                  TNode n,
                                                  CVC5_UNUSED bool check,
                                                  std::ostream* errOut)
{
  // for nullary operators, we only computeType for check=true, since they are
  // given TypeAttr() on creation
  Assert(check);
  if (!n.getTypeOrNull().isReal())
  {
    if (errOut)
    {
      (*errOut) << "expecting real type";
    }
    return TypeNode::null();
  }
  return nodeManager->realType();
}

TypeNode IAndTypeRule::preComputeType(NodeManager* nm, CVC5_UNUSED TNode n)
{
  return nm->integerType();
}
TypeNode IAndTypeRule::computeType(NodeManager* nodeManager,
                                   TNode n,
                                   bool check,
                                   std::ostream* errOut)
{
  Assert(n.getKind() == Kind::IAND)
      << "IAND typerule invoked for " << n << " instead of IAND kind";
  if (check)
  {
    TypeNode arg1 = n[0].getTypeOrNull();
    TypeNode arg2 = n[1].getTypeOrNull();
    Node op = n.getOperator();
    uint32_t bsize = op.getConst<IntAnd>().d_size;
    if (bsize <= 0)
    {
      if (errOut)
      {
        (*errOut) << "iand must be indexed by a positive integer. Index is: "
                  << bsize;
      }
      return TypeNode::null();
    }
    if (!isMaybeInteger(arg1) || !isMaybeInteger(arg2))
    {
      if (errOut)
      {
        (*errOut) << "expecting integer terms";
      }
      return TypeNode::null();
    }
  }
  return nodeManager->integerType();
}

TypeNode PowTypeRule::preComputeType(CVC5_UNUSED NodeManager* nm,
                                     CVC5_UNUSED TNode n)
{
  return TypeNode::null();
}

TypeNode PowTypeRule::computeType(CVC5_UNUSED NodeManager* nodeManager,
                                  TNode n,
                                  CVC5_UNUSED bool check,
                                  std::ostream* errOut)
{
  Assert(n.getKind() == Kind::POW);
  TypeNode arg1 = n[0].getTypeOrNull();
  TypeNode arg2 = n[1].getTypeOrNull();
  TypeNode t = arg1.leastUpperBound(arg2);
  if (t.isNull())
  {
    if (errOut)
    {
      (*errOut) << "expecting same arithmetic types to POW";
    }
    return TypeNode::null();
  }
  return t;
}

TypeNode IndexedRootPredicateTypeRule::preComputeType(NodeManager* nm,
                                                      CVC5_UNUSED TNode n)
{
  return nm->booleanType();
}
TypeNode IndexedRootPredicateTypeRule::computeType(NodeManager* nodeManager,
                                                   TNode n,
                                                   bool check,
                                                   std::ostream* errOut)
{
  // used internally, does not accept arguments of abstract type
  if (check)
  {
    TypeNode t1 = n[0].getTypeOrNull();
    if (!t1.isBoolean())
    {
      if (errOut)
      {
        (*errOut) << "expecting boolean term as first argument";
      }
      return TypeNode::null();
    }
    TypeNode t2 = n[1].getTypeOrNull();
    if (!t2.isRealOrInt())
    {
      if (errOut)
      {
        (*errOut) << "expecting polynomial as second argument";
      }
      return TypeNode::null();
    }
  }
  return nodeManager->booleanType();
}

TypeNode StarContainsTypeRule::preComputeType(NodeManager* nm,
                                              CVC5_UNUSED TNode n)
{
  return nm->booleanType();
}

TypeNode StarContainsTypeRule::computeType(NodeManager* nodeManager,
                                           TNode n,
                                           bool check,
                                           std::ostream* errOut)
{
  Assert(n.getKind() == Kind::STAR_CONTAINS);
  if (check)
  {
    // The first argument should be a function of type
    // (-> Int ... Int Bool). STAR_CONTAINS is not a closure, so its first
    // child may be any such term, e.g. a function array constant;
    // TheoryArith::ppStaticRewrite checks that it is a lambda.
    Node lambda = n[0];
    // remaining arguments should be elements of integer type
    std::vector<Node> arguments;
    for (size_t i = 1; i < n.getNumChildren(); i++)
    {
      arguments.push_back(n[i]);
    }

    bool anyIsNull = std::any_of(
        arguments.begin(), arguments.end(), [](Node x) { return x.isNull(); });

    if (lambda.isNull() || anyIsNull)
    {
      if (errOut)
      {
        (*errOut) << "expecting concrete types for STAR_CONTAINS operator";
      }
      return TypeNode::null();
    }

    TypeNode functionType = lambda.getType();
    if (!(functionType.isFunction()))
    {
      if (errOut)
      {
        (*errOut) << "Operator " << n.getKind()
                  << " expects a function as a first argument. "
                  << "Found a term of type '" << functionType << "'.";
      }
      return TypeNode::null();
    }

    std::vector<TypeNode> argTypes = functionType.getArgTypes();
    bool allInt = std::all_of(argTypes.begin(), argTypes.end(), [](TypeNode x) {
      return x.isInteger();
    });

    if (!(allInt
          && CVC5_EQUAL(functionType.getRangeType(),
                        nodeManager->booleanType())))
    {
      if (errOut)
      {
        (*errOut) << "Operator " << n.getKind()
                  << " expects a function that accepts only integer arguments "
                     "and returns a boolean."
                  << "Found a function of type '" << functionType << "'.";
      }
      return TypeNode::null();
    }

    if (argTypes.size() != arguments.size())
    {
      if (errOut)
      {
        (*errOut) << "The number of arguments " << arguments.size()
                  << "does not match the number of function arguments "
                  << argTypes.size();
      }
      return TypeNode::null();
    }

    allInt = std::all_of(arguments.begin(), arguments.end(), [](Node x) {
      return x.getType().isInteger();
    });

    if (!allInt)
    {
      if (errOut)
      {
        std::stringstream types;
        for (const Node& node : arguments)
        {
          types << node.getType();
        }

        (*errOut) << "Operator " << n.getKind() << " expects integer arguments "
                  << "Found arguments of types '" << types.str() << "'.";
      }
      return TypeNode::null();
    }
  }
  return nodeManager->booleanType();
}

namespace {
/**
 * Whether n is the list of coefficients of a univariate polynomial, i.e., an
 * SEXPR of rational constants. This is how the kinds of the univariate
 * coverings calculus represent polynomials.
 */
bool isCoefficientList(TNode n)
{
  return n.getKind() == Kind::SEXPR
         && std::all_of(n.begin(), n.end(), [](TNode c) {
              return c.getKind() == Kind::CONST_RATIONAL;
            });
}
}  // namespace

TypeNode SgnInvTypeRule::preComputeType(NodeManager* nm, CVC5_UNUSED TNode n)
{
  return nm->booleanType();
}

TypeNode SgnInvTypeRule::computeType(NodeManager* nm,
                                     TNode n,
                                     bool check,
                                     std::ostream* errOut)
{
  if (check)
  {
    if (!isCoefficientList(n[0]))
    {
      if (errOut)
      {
        (*errOut) << n.getKind()
                  << " expects a list of coefficients as the first argument.";
      }
      return TypeNode::null();
    }
    // The infinity markers are Real-sorted (RealNullaryOperatorTypeRule), so
    // the sort check alone accepts them in either position; the marker on
    // the wrong side must be rejected explicitly by kind.
    if (n[1].getKind() == Kind::PLUS_INFINITY
        || !n[1].getTypeOrNull().isRealOrInt())
    {
      if (errOut)
      {
        (*errOut) << n.getKind()
                  << " expects a real or MINUS_INFINITY as the second "
                     "argument.";
      }
      return TypeNode::null();
    }
    if (n[2].getKind() == Kind::MINUS_INFINITY
        || !n[2].getTypeOrNull().isRealOrInt())
    {
      if (errOut)
      {
        (*errOut) << n.getKind()
                  << " expects a real or PLUS_INFINITY as the third "
                     "argument.";
      }
      return TypeNode::null();
    }
  }
  return nm->booleanType();
}

TypeNode IsRootTypeRule::preComputeType(NodeManager* nm, CVC5_UNUSED TNode n)
{
  return nm->booleanType();
}

TypeNode IsRootTypeRule::computeType(NodeManager* nm,
                                     TNode n,
                                     bool check,
                                     std::ostream* errOut)
{
  if (check)
  {
    if (!isCoefficientList(n[0]))
    {
      if (errOut)
      {
        (*errOut) << n.getKind()
                  << " expects a list of coefficients as the first argument.";
      }
      return TypeNode::null();
    }
    if (!n[1].getTypeOrNull().isRealOrInt()
        || n[1].getKind() == Kind::PLUS_INFINITY
        || n[1].getKind() == Kind::MINUS_INFINITY)
    {
      if (errOut)
      {
        (*errOut) << n.getKind()
                  << " expects a finite real as the second argument.";
      }
      return TypeNode::null();
    }
  }
  return nm->booleanType();
}

TypeNode RealAlgebraicNumberWitnessTypeRule::preComputeType(NodeManager* nm,
                                                            CVC5_UNUSED TNode n)
{
  return nm->realType();
}

TypeNode RealAlgebraicNumberWitnessTypeRule::computeType(NodeManager* nm,
                                                         TNode n,
                                                         bool check,
                                                         std::ostream* errOut)
{
  if (check)
  {
    if (n[0].getKind() != Kind::SEXPR)
    {
      if (errOut)
      {
        (*errOut) << n.getKind() << " expects the Sturm sequence as an SEXPR.";
      }
      return TypeNode::null();
    }
    for (TNode p : n[0])
    {
      if (p.getKind() != Kind::SEXPR || p.getNumChildren() != 2
          || !isCoefficientList(p[0]) || !isCoefficientList(p[1]))
      {
        if (errOut)
        {
          (*errOut) << n.getKind()
                    << " expects pairs of coefficient lists as the Sturm "
                       "sequence.";
        }
        return TypeNode::null();
      }
    }
  }
  return nm->realType();
}

}  // namespace arith
}  // namespace theory
}  // namespace cvc5::internal
