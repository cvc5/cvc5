/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Arithmetic utilities regarding monomial sums.
 */

#include "theory/arith/arith_msum.h"

#include "theory/arith/arith_utilities.h"
#include "theory/rewriter.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {

bool ArithMSum::getMonomial(Node n, Node& c, Node& v)
{
  if (n.getKind() == Kind::MULT && n.getNumChildren() == 2 && n[0].isConst())
  {
    c = n[0];
    v = n[1];
    return true;
  }
  return false;
}

bool ArithMSum::getMonomial(Node n, std::map<Node, Node>& msum)
{
  if (n.isConst())
  {
    if (msum.find(Node::null()) == msum.end())
    {
      msum[Node::null()] = n;
      return true;
    }
  }
  else if (n.getKind() == Kind::MULT && n.getNumChildren() == 2
           && n[0].isConst())
  {
    if (msum.find(n[1]) == msum.end())
    {
      msum[n[1]] = n[0];
      return true;
    }
  }
  else
  {
    if (msum.find(n) == msum.end())
    {
      msum[n] = Node::null();
      return true;
    }
  }
  return false;
}

bool ArithMSum::getMonomialSum(Node n, std::map<Node, Node>& msum)
{
  if (n.getKind() == Kind::ADD)
  {
    for (Node nc : n)
    {
      if (!getMonomial(nc, msum))
      {
        return false;
      }
    }
    return true;
  }
  return getMonomial(n, msum);
}

bool ArithMSum::getMonomialSumLit(Node lit, std::map<Node, Node>& msum)
{
  if (lit.getKind() == Kind::GEQ
      || (lit.getKind() == Kind::EQUAL && lit[0].getType().isRealOrInt()))
  {
    if (getMonomialSum(lit[0], msum))
    {
      if (lit[1].isConst() && lit[1].getConst<Rational>().isZero())
      {
        return true;
      }
      else
      {
        // subtract the other side
        std::map<Node, Node> msum2;
        NodeManager* nm = lit.getNodeManager();
        if (getMonomialSum(lit[1], msum2))
        {
          for (std::map<Node, Node>::iterator it = msum2.begin();
               it != msum2.end();
               ++it)
          {
            std::map<Node, Node>::iterator it2 = msum.find(it->first);
            if (it2 != msum.end())
            {
              Rational r1 = it2->second.isNull()
                                ? Rational(1)
                                : it2->second.getConst<Rational>();
              Rational r2 = it->second.isNull()
                                ? Rational(1)
                                : it->second.getConst<Rational>();
              msum[it->first] = nm->mkConstRealOrInt(r1 - r2);
            }
            else
            {
              msum[it->first] =
                  it->second.isNull()
                      ? nm->mkConstInt(Rational(-1))
                      : nm->mkConstRealOrInt(-it->second.getConst<Rational>());
            }
          }
          return true;
        }
      }
    }
  }
  return false;
}

Node ArithMSum::mkNode(NodeManager* nm, const std::map<Node, Node>& msum)
{
  std::vector<Node> children;
  for (std::map<Node, Node>::const_iterator it = msum.begin(); it != msum.end();
       ++it)
  {
    Node m;
    if (!it->first.isNull())
    {
      m = mkCoeffTerm(it->second, it->first);
    }
    else
    {
      Assert(!it->second.isNull());
      m = it->second;
    }
    children.push_back(m);
  }
  return children.size() > 1
             ? nm->mkNode(Kind::ADD, children)
             : (children.size() == 1 ? children[0]
                                     : nm->mkConstInt(Rational(0)));
}

Node ArithMSum::mkCoeffTerm(Node c, Node t)
{
  if (c.isNull())
  {
    return t;
  }
  Assert(c.isConst());
  NodeManager* nm = t.getNodeManager();
  Rational r = c.getConst<Rational>();
  TypeNode tt = t.getType();
  // ensure no mixed arithmetic
  if (!r.isIntegral())
  {
    if (!tt.isReal())
    {
      Assert(tt.isInteger());
      return nm->mkNode(Kind::MULT, c, nm->mkNode(Kind::TO_REAL, t));
    }
  }
  return nm->mkNode(
      Kind::MULT, nm->mkConstRealOrInt(tt, c.getConst<Rational>()), t);
}

int ArithMSum::isolate(
    Node v, const std::map<Node, Node>& msum, Node& veq_c, Node& val, Kind k)
{
  Assert(veq_c.isNull());
  std::map<Node, Node>::const_iterator itv = msum.find(v);
  if (itv != msum.end())
  {
    bool isReal = v.getType().isReal();
    NodeManager* nm = v.getNodeManager();
    std::vector<Node> children;
    Rational r =
        itv->second.isNull() ? Rational(1) : itv->second.getConst<Rational>();
    if (r.sgn() != 0)
    {
      TypeNode vtn = v.getType();
      for (std::map<Node, Node>::const_iterator it = msum.begin();
           it != msum.end();
           ++it)
      {
        if (it->first != v)
        {
          Node m;
          if (!it->first.isNull())
          {
            m = mkCoeffTerm(it->second, it->first);
          }
          else
          {
            m = it->second;
          }
          if (isReal && !m.getType().isReal())
          {
            Assert(m.getType().isInteger());
            m = arith::castToReal(nm, m);
          }
          children.push_back(m);
        }
      }
      val = children.size() > 1
                ? nm->mkNode(Kind::ADD, children)
                : (children.size() == 1
                       ? children[0]
                       : nm->mkConstRealOrInt(v.getType(), Rational(0)));
      if (!r.isOne() && !r.isNegativeOne())
      {
        if (vtn.isInteger())
        {
          veq_c = nm->mkConstRealOrInt(r.abs());
        }
        else
        {
          val = nm->mkNode(
              Kind::MULT, val, nm->mkConstReal(Rational(1) / r.abs()));
        }
      }
      val = r.sgn() == 1
                ? nm->mkNode(Kind::MULT,
                             nm->mkConstRealOrInt(val.getType(), Rational(-1)),
                             val)
                : val;
      return (r.sgn() == 1 || k == Kind::EQUAL) ? 1 : -1;
    }
  }
  return 0;
}

int ArithMSum::isolate(
    Node v, const std::map<Node, Node>& msum, Node& veq, Kind k, bool doCoeff)
{
  Node veq_c;
  Node val;
  // isolate v in the (in)equality
  int ires = isolate(v, msum, veq_c, val, k);
  if (ires != 0)
  {
    NodeManager* nm = v.getNodeManager();
    Node vc = v;
    if (!veq_c.isNull())
    {
      if (doCoeff)
      {
        vc = nm->mkNode(Kind::MULT, veq_c, vc);
      }
      else
      {
        return 0;
      }
    }
    bool inOrder = ires == 1;
    // ensure type is correct for equality
    if (k == Kind::EQUAL)
    {
      bool vci = vc.getType().isInteger();
      bool vi = val.getType().isInteger();
      if (!vci && vi)
      {
        val = nm->mkNode(Kind::TO_REAL, val);
      }
      else if (vci && !vi)
      {
        // Since val has real type, an equality of the required form would
        // require rounding val to an integer. However, (= vc (to_int val)) is
        // weaker than ([msum] = 0) when val is not integral, e.g. when val is
        // (- r s) for reals r and s. Hence, we fail.
        return 0;
      }
      AssertEqual(val.getType(), vc.getType())
          << val << " " << vc << " " << val.getType() << " " << vc.getType();
    }
    veq = nm->mkNode(k, inOrder ? vc : val, inOrder ? val : vc);
  }
  return ires;
}

Node ArithMSum::solveEqualityFor(Node lit, Node v)
{
  Assert(lit.getKind() == Kind::EQUAL);
  // first look directly at sides
  TypeNode tn = lit[0].getType();
  for (unsigned r = 0; r < 2; r++)
  {
    if (lit[r] == v)
    {
      return lit[1 - r];
    }
  }
  if (tn.isRealOrInt())
  {
    std::map<Node, Node> msum;
    if (ArithMSum::getMonomialSumLit(lit, msum))
    {
      Node val, veqc;
      if (ArithMSum::isolate(v, msum, veqc, val, Kind::EQUAL) != 0)
      {
        if (veqc.isNull())
        {
          // in this case, we have an integer equality with a coefficient
          // on the variable we solved for that could not be eliminated,
          // hence we fail.
          return val;
        }
      }
    }
  }
  return Node::null();
}

bool ArithMSum::decompose(Node n, Node v, Node& coeff, Node& rem)
{
  std::map<Node, Node> msum;
  if (getMonomialSum(n, msum))
  {
    std::map<Node, Node>::iterator it = msum.find(v);
    if (it == msum.end())
    {
      return false;
    }
    else
    {
      coeff = it->second;
      msum.erase(v);
      rem = mkNode(n.getNodeManager(), msum);
      return true;
    }
  }
  return false;
}

void ArithMSum::debugPrintMonomialSum(std::map<Node, Node>& msum,
                                      CVC5_UNUSED const char* c)
{
  for (std::map<Node, Node>::iterator it = msum.begin(); it != msum.end(); ++it)
  {
    Trace(c) << "  ";
    if (!it->second.isNull())
    {
      Trace(c) << it->second;
      if (!it->first.isNull())
      {
        Trace(c) << " * ";
      }
    }
    if (!it->first.isNull())
    {
      Trace(c) << it->first;
    }
    Trace(c) << std::endl;
  }
  Trace(c) << std::endl;
}

}  // namespace theory
}  // namespace cvc5::internal
