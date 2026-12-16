/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * A generic utility for inferring proofs for arithmetic lemmas.
 */

#include "theory/arith/arith_proof_rcons.h"

#include "proof/conv_proof_generator.h"
#include "proof/proof.h"
#include "proof/proof_checker.h"
#include "proof/proof_node.h"
#include "proof/proof_node_manager.h"
#include "theory/arith/arith_msum.h"
#include "theory/arith/arith_proof_utilities.h"
#include "theory/arith/arith_subs.h"
#include "theory/arith/rewriter/rewrite_atom.h"
#include "util/rational.h"

namespace cvc5::internal {
namespace theory {
namespace arith {

namespace {

/**
 * Returns true if lit iff (>= lhs rhs) for constant rhs.
 */
bool getGeqBound(const Node& lit, Node& lhs, Rational& rhs)
{
  if (lit.getKind() != Kind::GEQ || lit[1].getKind() != Kind::CONST_INTEGER)
  {
    return false;
  }
  lhs = lit[0];
  rhs = lit[1].getConst<Rational>();
  return true;
}

/**
 * The equality sum_v first[v]*v = 0, where the null node stands for the
 * constant one, together with the multipliers of the input equalities whose
 * sum it is.
 */
using DioRow = std::pair<std::map<Node, Integer>, std::vector<Rational>>;

/** Adds c times the row r to the row s. */
void addRow(DioRow& s, const Integer& c, const DioRow& r)
{
  for (const std::pair<const Node, Integer>& p : r.first)
  {
    Integer b = s.first[p.first] + c * p.second;
    if (b.isZero())
    {
      s.first.erase(p.first);
    }
    else
    {
      s.first[p.first] = b;
    }
  }
  for (size_t i = 0, nmult = s.second.size(); i < nmult; i++)
  {
    s.second[i] = s.second[i] + Rational(c) * r.second[i];
  }
}

/**
 * Returns true if the equalities of rows have no integer solution. If so, sets
 * mult to integer multipliers of the input equalities such that the gcd of the
 * coefficients of the variables of their sum does not divide its constant.
 *
 * This is the procedure of linear/dio_solver.h, keeping track of the
 * multipliers only: we eliminate a variable with a unit coefficient, and
 * otherwise reduce the other coefficients of an equality modulo its smallest
 * coefficient by a change of variables, which does not change the multipliers.
 */
bool findGcdConflict(std::vector<DioRow>& rows, std::vector<Integer>& mult)
{
  while (!rows.empty())
  {
    // divide each row by the gcd of its coefficients, or find a conflict
    for (size_t i = 0; i < rows.size();)
    {
      Integer g;
      Integer c;
      for (const std::pair<const Node, Integer>& p : rows[i].first)
      {
        if (p.first.isNull())
        {
          c = p.second;
        }
        else
        {
          g = g.gcd(p.second);
        }
      }
      if (g.isZero() && c.isZero())
      {
        rows.erase(rows.begin() + i);
        continue;
      }
      if (g.isZero() || !g.divides(c))
      {
        Integer den(1);
        for (const Rational& m : rows[i].second)
        {
          den = den.lcm(m.getDenominator());
        }
        for (const Rational& m : rows[i].second)
        {
          mult.push_back((m * Rational(den)).getNumerator());
        }
        return true;
      }
      for (std::pair<const Node, Integer>& p : rows[i].first)
      {
        p.second = p.second.exactQuotient(g);
      }
      for (Rational& m : rows[i].second)
      {
        m = m / Rational(g);
      }
      i++;
    }
    // find the variable x of row ri with the smallest coefficient a
    size_t ri = 0;
    Node x;
    Integer a;
    for (size_t i = 0, nrows = rows.size(); i < nrows; i++)
    {
      for (const std::pair<const Node, Integer>& p : rows[i].first)
      {
        if (!p.first.isNull() && (x.isNull() || p.second.abs() < a.abs()))
        {
          ri = i;
          x = p.first;
          a = p.second;
        }
      }
    }
    if (x.isNull())
    {
      break;
    }
    if (a.abs().isOne())
    {
      // eliminate x from the other rows
      DioRow r = rows[ri];
      rows.erase(rows.begin() + ri);
      for (DioRow& s : rows)
      {
        std::map<Node, Integer>::iterator it = s.first.find(x);
        if (it != s.first.end())
        {
          addRow(s, -it->second * a, r);
        }
      }
      continue;
    }
    // Replace x by x - sum_v q_v*v in all rows, where q_v is the floor of
    // the coefficient of v in row ri divided by a. This reduces the
    // coefficients of row ri other than a modulo a.
    DioRow sub;
    sub.second.resize(rows[ri].second.size());
    for (const std::pair<const Node, Integer>& p : rows[ri].first)
    {
      if (p.first != x)
      {
        sub.first[p.first] = -p.second.floorDivideQuotient(a);
      }
    }
    for (DioRow& s : rows)
    {
      std::map<Node, Integer>::iterator it = s.first.find(x);
      if (it != s.first.end())
      {
        Integer b = it->second;
        addRow(s, b, sub);
      }
    }
  }
  return false;
}

}  // namespace

ArithProofRCons::ArithProofRCons(Env& env, TrustId id) : EnvObj(env), d_id(id)
{
  d_false = nodeManager()->mkConst(false);
}

ArithProofRCons::~ArithProofRCons() {}

bool ArithProofRCons::solveEquality(CDProof& cdp,
                                    TConvProofGenerator& tcnv,
                                    ArithSubs& asubs,
                                    const Node& as)
{
  Assert(as.getKind() == Kind::EQUAL);
  Node asr = rewrite(as);
  if (asr.getKind() == Kind::EQUAL)
  {
    // Equalities are not normalized by the rewriter, see
    // rewriter::normalizeEquality. We normalize here, since otherwise the
    // monomial we are solving for may have an explicit coefficient of one
    // below, e.g. the monomial (str.len a) has coefficient one in the normal
    // form (= (str.len a) (* 2 x)) but has an explicit coefficient in
    // (= 0 (+ (* 2 x) (* (- 1) (str.len a)))), in which case we would fail to
    // solve for it.
    asr = rewriter::normalizeEquality(nodeManager(), asr);
    // Normalization preserves the operand type, even for an equality
    // between two integers embedded in the reals. Solve for the integer
    // itself so the substitution applies both under and outside to_real.
    // The polynomial normalization proof below justifies dropping the casts.
    if (asr.getKind() == Kind::EQUAL && asr[0].getKind() == Kind::TO_REAL
        && asr[1].getKind() == Kind::TO_REAL)
    {
      asr = asr[0][0].eqNode(asr[1][0]);
    }
  }
  Trace("arith-proof-rcons") << "...under subs+rewrite: " << asr << std::endl;
  // see if there is a variable to solve for
  std::map<Node, Node> msum;
  // Use rewritten form to get the monomial, we will prove a = as by tcnv
  // and as = (v = val) by MACRO_SR_PRED_TRANSFORM below.
  if (!ArithMSum::getMonomialSumLit(asr, msum))
  {
    Trace("arith-proof-rcons") << "......failed msum" << std::endl;
    return false;
  }
  for (const std::pair<const Node, Node>& m : msum)
  {
    if (m.first.isNull() || !m.second.isNull())
    {
      Trace("arith-proof-rcons") << "......nonfactor " << m.first << " ("
                                 << m.second << ")" << std::endl;
      continue;
    }
    // Do not solve for terms whose arguments are traversed when applying the
    // substitution, e.g. (to_real (* 2 u)). Otherwise, a later substitution
    // for u would not apply to this term, and the equality would be lost.
    if (m.first.getKind() == Kind::TO_REAL && m.first[0].getNumChildren() > 0
        && ArithSubs::shouldTraverse(m.first[0], false))
    {
      Trace("arith-proof-rcons") << "......non-atomic " << m.first << std::endl;
      continue;
    }
    Node veq_c, val;
    int ires = ArithMSum::isolate(m.first, msum, veq_c, val, Kind::EQUAL);
    if (ires == 0 || !veq_c.isNull())
    {
      Trace("arith-proof-rcons") << "......no isolate " << m.first << std::endl;
      continue;
    }
    Trace("arith-proof-rcons")
        << "SUBS: " << m.first << " = " << val << std::endl;
    Node eq = m.first.eqNode(val);
    if (!CDProof::isSame(as, eq))
    {
      // Note the solved equality is typically equivalent to as up to
      // polynomial normalization only, and not under rewriting alone, since
      // equalities are not normalized by the rewriter, see
      // rewriter::normalizeEquality.
      if (addArithPolyNormRel(cdp, as, eq))
      {
        cdp.addStep(eq, ProofRule::EQ_RESOLVE, {as, as.eqNode(eq)}, {});
      }
      else
      {
        cdp.addStep(eq, ProofRule::MACRO_SR_PRED_TRANSFORM, {as}, {eq});
      }
    }
    // to ensure a fixed point substitution, we apply the current
    // substitution to the range of previous substitutions
    if (!asubs.empty())
    {
      ArithSubs stmp;
      stmp.add(m.first, val);
      for (size_t i = 0, ns = asubs.d_subs.size(); i < ns; i++)
      {
        asubs.d_subs[i] = stmp.applyArith(asubs.d_subs[i], false);
      }
    }
    asubs.add(m.first, val);
    tcnv.addRewriteStep(m.first, val, &cdp);
    return true;
  }
  Trace("arith-proof-rcons")
      << "...failed solve equality (no factor)" << std::endl;
  return false;
}

Node ArithProofRCons::applySR(ArithSubs& asubs, const Node& a)
{
  Node as = asubs.applyArith(a, false);
  return rewrite(as);
}

Node ArithProofRCons::applySR(CDProof& cdp,
                              TConvProofGenerator& tcnv,
                              ArithSubs& asubs,
                              const Node& a)
{
  Node as = asubs.applyArith(a, false);
  Node asr = rewrite(as);
  Trace("arith-proof-rcons") << "...have " << asr << std::endl;
  if (a != as)
  {
    std::shared_ptr<ProofNode> pfn = tcnv.getProofForRewriting(a);
    Assert(pfn->getResult()[1] == as)
        << "no-solve: got " << pfn->getResult()[1] << ", expected " << as;
    cdp.addProof(pfn);
    cdp.addStep(as, ProofRule::EQ_RESOLVE, {a, a.eqNode(as)}, {});
  }
  if (!CDProof::isSame(as, asr))
  {
    cdp.addStep(asr, ProofRule::MACRO_SR_PRED_TRANSFORM, {as}, {asr});
  }
  return asr;
}

bool ArithProofRCons::tightenBound(CDProof& cdp,
                                   TConvProofGenerator& tcnv,
                                   ArithSubs& asubs,
                                   const std::vector<Node>& diseqs,
                                   Node& bound)
{
  Assert(bound.getKind() == Kind::GEQ || bound.getKind() == Kind::LEQ);
  bool isLower = bound.getKind() == Kind::GEQ;
  Node deq = bound[0].eqNode(bound[1]).notNode();
  for (const Node& d : diseqs)
  {
    // Use the form after substitution but before rewriting, which is the
    // form that applySR below proves.
    Node ds = asubs.applyArith(d, false);
    std::shared_ptr<ProofNode> pfe =
        mkArithPolyNormRel(cdp.getManager(), ds, deq);
    if (pfe == nullptr)
    {
      continue;
    }
    Trace("arith-proof-rcons")
        << "......tighten " << bound << " by " << deq << std::endl;
    applySR(cdp, tcnv, asubs, d);
    if (ds != deq)
    {
      cdp.addProof(pfe);
      cdp.addStep(deq, ProofRule::EQ_RESOLVE, {ds, ds.eqNode(deq)}, {});
    }
    // e.g. (>= t c) and (not (= t c)) imply (> t c), which implies (>= t c+1)
    NodeManager* nm = nodeManager();
    Node strict = nm->mkNode(isLower ? Kind::GT : Kind::LT, bound[0], bound[1]);
    cdp.addStep(strict, ProofRule::ARITH_TRICHOTOMY, {bound, deq}, {});
    Rational c = bound[1].getConst<Rational>() + Rational(isLower ? 1 : -1);
    bound = nm->mkNode(bound.getKind(), bound[0], nm->mkConstInt(c));
    cdp.addStep(bound,
                isLower ? ProofRule::INT_TIGHT_LB : ProofRule::INT_TIGHT_UB,
                {strict},
                {});
    return true;
  }
  return false;
}

bool ArithProofRCons::proveGcdConflict(CDProof& cdp,
                                       TConvProofGenerator& tcnv,
                                       ArithSubs& asubs,
                                       const std::vector<Node>& lits)
{
  // the literals that are integer equalities after substitution+rewriting
  std::vector<Node> eqs;
  std::vector<DioRow> rows;
  for (const Node& a : lits)
  {
    Node ar = applySR(asubs, a);
    std::map<Node, Node> msum;
    if (ar.getKind() != Kind::EQUAL || !ar[0].getType().isInteger()
        || !ar[1].getType().isInteger()
        || !ArithMSum::getMonomialSumLit(ar, msum))
    {
      continue;
    }
    DioRow& r = rows.emplace_back();
    for (const std::pair<const Node, Node>& m : msum)
    {
      Integer c = m.second.isNull()
                      ? Integer(1)
                      : m.second.getConst<Rational>().getNumerator();
      if (!c.isZero())
      {
        r.first[m.first] = c;
      }
    }
    eqs.push_back(a);
  }
  for (size_t i = 0, neqs = eqs.size(); i < neqs; i++)
  {
    rows[i].second.resize(neqs);
    rows[i].second[i] = Rational(1);
  }
  std::vector<Integer> mult;
  if (!findGcdConflict(rows, mult))
  {
    return false;
  }
  // Summing the equalities scaled by mult and by its negation gives (<= L C)
  // and (<= (- L) (- C)), where the gcd of the coefficients of L does not
  // divide C. Since the rewriter tightens integer inequalities, they rewrite
  // to an atom and its negation, or one of them rewrites to false.
  NodeManager* nm = nodeManager();
  std::vector<Node> children;
  std::vector<Node> args[2];
  for (size_t i = 0, neqs = eqs.size(); i < neqs; i++)
  {
    if (!mult[i].isZero())
    {
      children.push_back(applySR(cdp, tcnv, asubs, eqs[i]));
      args[0].push_back(nm->mkConstInt(Rational(mult[i])));
      args[1].push_back(nm->mkConstInt(Rational(-mult[i])));
    }
  }
  if (children.size() < 2)
  {
    return false;
  }
  ProofChecker* pc = cdp.getManager()->getChecker();
  Node bounds[2];
  for (size_t j = 0; j < 2; j++)
  {
    Node sum =
        pc->checkDebug(ProofRule::MACRO_ARITH_SCALE_SUM_UB, children, args[j]);
    bounds[j] = rewrite(sum);
    cdp.addStep(sum, ProofRule::MACRO_ARITH_SCALE_SUM_UB, children, args[j]);
    cdp.addStep(
        bounds[j], ProofRule::MACRO_SR_PRED_TRANSFORM, {sum}, {bounds[j]});
    if (bounds[j] == d_false)
    {
      return true;
    }
  }
  if (bounds[0] != bounds[1].negate())
  {
    return false;
  }
  size_t ipos = bounds[0].getKind() == Kind::NOT ? 1 : 0;
  cdp.addStep(d_false, ProofRule::CONTRA, {bounds[ipos], bounds[1 - ipos]}, {});
  return true;
}

std::shared_ptr<ProofNode> ArithProofRCons::getProofFor(Node fact)
{
  Trace("arith-proof-rcons") << "ArithProofRCons: prove " << fact << std::endl;
  CDProof cdp(d_env);
  bool success = false;
  // ARITH_DIO_LEMMA can typically be reconstructed via substitution+rewriting.
  if (d_id == TrustId::ARITH_DIO_LEMMA)
  {
    Assert(fact.getKind() == Kind::NOT);
    std::vector<Node> assumps;
    if (fact[0].getKind() == Kind::AND)
    {
      assumps.insert(assumps.end(), fact[0].begin(), fact[0].end());
    }
    else
    {
      assumps.push_back(fact[0]);
    }
    ArithSubs asubs;
    std::vector<Node> assumpsNoSolve;
    // Do not traverse non-linear terms
    ArithSubsTermContext astc(false);
    // This proof generator is intended to provide proofs for asubs.applyArith.
    // In particular, we maintain the invariant that if
    // asubs.applyArith(a) = as, then tcnv.getProofForRewriting(a) returns a
    // proof of (= a as).
    TConvProofGenerator tcnv(d_env,
                             nullptr,
                             TConvPolicy::FIXPOINT,
                             TConvCachePolicy::NEVER,
                             "ArithRConsTConv",
                             &astc);
    // if we have not yet found a contradiction, we look for contradictions, or
    // further entailed equalities.
    bool addedSubs = true;
    std::unordered_set<Node> solved;
    // the assumptions and the equalities inferred by trichotomy
    std::vector<Node> eqs = assumps;
    while (!success && addedSubs)
    {
      Trace("arith-proof-rcons") << "==== Iterate" << std::endl;
      addedSubs = false;
      // check if two unsolved literals rewrite to the negation of one another
      std::map<Node, bool> pols;
      std::map<Node, Node> psrc;
      std::map<Node, bool>::iterator itp;
      std::map<Node, Node> boundingLits[2];
      std::vector<Node> diseqLits;
      for (const Node& a : assumps)
      {
        if (solved.find(a) != solved.end())
        {
          // already solved
          continue;
        }
        Trace("arith-proof-rcons") << "- process " << a << std::endl;
        Node as = asubs.applyArith(a, false);
        Node asr = rewrite(as);
        Trace("arith-proof-rcons") << "  - SR to " << asr << std::endl;
        if (asr == d_false)
        {
          Trace("arith-proof-rcons") << "...success!" << std::endl;
          // apply substitution + rewriting again, with proofs
          applySR(cdp, tcnv, asubs, a);
          success = true;
          break;
        }
        // if its an equality, try to turn it into a substitution
        if (asr.getKind() == Kind::EQUAL)
        {
          // must remember the proof prior to changing the substitution
          std::shared_ptr<ProofNode> pfn;
          if (a != as)
          {
            pfn = tcnv.getProofForRewriting(a);
          }
          if (solveEquality(cdp, tcnv, asubs, as))
          {
            addedSubs = true;
            solved.insert(a);
            if (pfn != nullptr)
            {
              cdp.addProof(pfn);
              cdp.addStep(as, ProofRule::EQ_RESOLVE, {a, a.eqNode(as)}, {});
            }
          }
          continue;
        }
        bool pol = asr.getKind() != Kind::NOT;
        Node aslit = pol ? asr : asr[0];
        // remember disequalities, which may be used to tighten bounds below
        if (!pol && aslit.getKind() == Kind::EQUAL)
        {
          diseqLits.push_back(a);
        }
        itp = pols.find(aslit);
        // look for conflicting atoms
        if (itp != pols.end())
        {
          if (itp->second != pol)
          {
            // apply substitution + rewriting again, with proofs
            Node a1 = applySR(cdp, tcnv, asubs, a);
            Assert(a1 == asr);
            Node a2 = applySR(cdp, tcnv, asubs, psrc[aslit]);
            Assert(a2 == asr.negate());
            Node asn = aslit.notNode();
            cdp.addStep(d_false, ProofRule::CONTRA, {aslit, asn}, {});
            success = true;
            Trace("arith-proof-rcons") << "......contradiction" << std::endl;
            break;
          }
        }
        else
        {
          pols[aslit] = pol;
          psrc[aslit] = a;
        }
        // otherwise remember bounds
        if (aslit.getKind() == Kind::GEQ)
        {
          boundingLits[pol ? 0 : 1][aslit[0]] = a;
        }
      }
      // if not successful, see if we can use trichotomy to infer that
      // upper, lower bounds entail an equality.
      if (!success)
      {
        std::map<Node, Node>& bl0 = boundingLits[0];
        std::map<Node, Node>& bl1 = boundingLits[1];
        std::map<Node, Node>::iterator itb;
        Rational negone(-1);
        NodeManager* nm = nodeManager();
        for (const std::pair<const Node, Node>& bl : bl0)
        {
          itb = bl1.find(bl.first);
          if (itb == bl1.end())
          {
            continue;
          }
          // reconstruct the literals of the form
          // (>= t c1) and (not (>= t c2)).
          Node l1 = applySR(asubs, bl.second);
          l1 = l1.getKind() == Kind::NOT ? l1[0] : l1;
          Node l2 = applySR(asubs, itb->second);
          l2 = l2.getKind() == Kind::NOT ? l2[0] : l2;
          Trace("arith-proof-rcons") << "......dual binding lits " << l1
                                     << ", not " << l2 << std::endl;
          Node lhs1, lhs2;
          Rational c1, c2;
          if (!getGeqBound(l1, lhs1, c1) || !getGeqBound(l2, lhs2, c2)
              || lhs1 != lhs2)
          {
            continue;
          }
          // t is in the range [c1, c2-1]. We use disequalities to narrow
          // this range; if it becomes a single value c, this implies t = c.
          Rational lo = c1;
          Rational hi = c2 + negone;
          if (lo > hi || !lhs1.getType().isInteger()
              || (lo < hi && diseqLits.empty()))
          {
            continue;
          }
          // apply substitution + rewriting with proofs now
          applySR(cdp, tcnv, asubs, bl.second);
          applySR(cdp, tcnv, asubs, itb->second);
          // (not (>= t c2)) implies (<= t c2-1), since t is integer
          Node lb = l1;
          Node ub = nm->mkNode(Kind::LEQ, lhs1, nm->mkConstInt(hi));
          cdp.addStep(
              ub, ProofRule::MACRO_SR_PRED_TRANSFORM, {l2.notNode()}, {ub});
          while (lo < hi)
          {
            if (tightenBound(cdp, tcnv, asubs, diseqLits, lb))
            {
              lo = lo + Rational(1);
            }
            else if (tightenBound(cdp, tcnv, asubs, diseqLits, ub))
            {
              hi = hi + negone;
            }
            else
            {
              break;
            }
          }
          if (lo != hi)
          {
            continue;
          }
          Node eq = lhs1.eqNode(lb[1]);
          cdp.addStep(eq, ProofRule::ARITH_TRICHOTOMY, {lb, ub}, {});
          Trace("arith-proof-rcons")
              << ".......solves to " << eq << " by trichotomy" << std::endl;
          if (solveEquality(cdp, tcnv, asubs, eq))
          {
            addedSubs = true;
            solved.insert(bl.second);
            solved.insert(itb->second);
            break;
          }
          eqs.push_back(eq);
          // NOTE: otherwise if c1 > c2-1, this implies a contradiction,
          // although it appears that this case does not happen in DIO lemmas.
          // If it did, we would fail with a proof hole here.
        }
      }
    }
    // The remaining equalities may have no integer solution although none of
    // their variables has a unit coefficient.
    if (!success)
    {
      success = proveGcdConflict(cdp, tcnv, asubs, eqs);
    }
    if (success)
    {
      cdp.addStep(fact, ProofRule::SCOPE, {d_false}, assumps);
    }
  }
  if (!success)
  {
    Trace("arith-proof-rcons") << "...failed!" << std::endl;
    cdp.addTrustedStep(fact, d_id, {}, {});
  }
  return cdp.getProofFor(fact);
}

std::string ArithProofRCons::identify() const { return "ArithProofRCons"; }

}  // namespace arith
}  // namespace theory
}  // namespace cvc5::internal
