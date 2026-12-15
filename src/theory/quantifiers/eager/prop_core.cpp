/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The Boolean search of the eager E-matching core.
 *
 * Ported from Z3: the Boolean part of src/smt/smt_context.cpp,
 * src/smt/smt_internalizer.cpp.
 * Z3 is Copyright (c) Microsoft Corporation and licensed under the MIT
 * License, see licenses/z3-LICENSE.
 */

#include "theory/quantifiers/eager/prop_core.h"

#include <algorithm>

#include "base/output.h"
#include "expr/node_algorithm.h"
#include "expr/node_manager.h"
#include "smt/env.h"
#include "theory/quantifiers/eager/smt_context.h"
#include "util/resource_manager.h"

namespace cvc5::internal {
namespace theory::quantifiers::eager {

PropCore::PropCore(Env& env, SmtContext& ctx, Statistics& stats)
    : EnvObj(env),
      d_ctx(ctx),
      d_stats(stats),
      d_relevancyPropagator(new RelevancyPropagator(
          *this, ctx.getEGraph(), ctx.getTrailStack(), stats)),
      d_auxClauses(ctx.getTrailStack().getContext(), true, RetireCleanup{this}),
      d_assignedLiterals(
          ctx.getTrailStack().getContext(), true, UnassignCleanup{this}),
      d_qhead(0),
      d_conflict(false),
      d_assertedInconsistent(ctx.getTrailStack().getContext(), false),
      d_mkBoolVarTrail(*this)
{
}

PropCore::~PropCore() {}

void PropCore::initTrue(TNode t)
{
  mkBoolVar(t);
  Assert(getBoolVar(t) == s_trueBoolVar);
  Assert(s_trueLiteral.getSatVariable() == s_trueBoolVar);
  d_assignment[s_trueLiteral.toInt()] = SAT_VALUE_TRUE;
  d_assignment[s_falseLiteral.toInt()] = SAT_VALUE_FALSE;
}

// ------------------------------------------------- the Boolean structure

void PropCore::mkGateConstraints(TNode n)
{
  switch (n.getKind())
  {
    case Kind::NOT: mkNotCnstr(n); break;
    case Kind::AND:
      mkAndCnstr(n);
      addAndRelWatches(n);
      break;
    case Kind::OR:
      mkOrCnstr(n);
      addOrRelWatches(n);
      break;
    case Kind::IMPLIES:
      mkImpliesCnstr(n);
      addImpliesRelWatches(n);
      break;
    case Kind::EQUAL:
      if (n[0].getType().isBoolean())
      {
        mkIffCnstr(n, false);
      }
      break;
    case Kind::ITE:
      mkIteCnstr(n);
      addIteRelWatches(n);
      break;
    case Kind::XOR: mkIffCnstr(n, true); break;
    case Kind::CONST_BOOLEAN: break;
    case Kind::DISTINCT:
      Unreachable() << "eager-e-matching: formula has not been simplified: "
                    << n;
    default: break;
  }
}

void PropCore::mkClause(SatLiteral l1, SatLiteral l2)
{
  SatLiteral ls[2] = {l1, l2};
  mkClause(2, ls);
}

void PropCore::mkClause(SatLiteral l1, SatLiteral l2, SatLiteral l3)
{
  SatLiteral ls[3] = {l1, l2, l3};
  mkClause(3, ls);
}

void PropCore::addAndRelWatches(TNode n)
{
  for (const Node& arg : n)
  {
    // if one child is assigned false, the and-parent must be notified
    addGateWatch(~getLiteral(arg), n);
  }
}

void PropCore::addOrRelWatches(TNode n)
{
  for (const Node& arg : n)
  {
    // if one child is assigned true, the or-parent must be notified
    addGateWatch(getLiteral(arg), n);
  }
}

void PropCore::addImpliesRelWatches(TNode n)
{
  addGateWatch(~getLiteral(n[0]), n);
  addGateWatch(getLiteral(n[1]), n);
}

void PropCore::addIteRelWatches(TNode n)
{
  SatLiteral l = getLiteral(n[0]);
  // when the condition of an ite is assigned, the ite-parent is notified
  addGateWatch(l, n);
  addGateWatch(~l, n);
}

void PropCore::mkNotCnstr(TNode n)
{
  Assert(bInternalized(n));
  SatVariable v = getBoolVar(n);
  SatLiteral l(v, false);
  SatLiteral c = getLiteral(n[0]);
  mkClause(~l, ~c);
  mkClause(l, c);
}

void PropCore::mkAndCnstr(TNode n)
{
  SatLiteral l = getLiteral(n);
  std::vector<SatLiteral> buffer;
  buffer.push_back(l);
  for (const Node& arg : n)
  {
    SatLiteral lArg = getLiteral(arg);
    mkClause(~l, lArg);
    buffer.push_back(~lArg);
  }
  mkClause(buffer.size(), buffer.data());
}

void PropCore::mkOrCnstr(TNode n)
{
  SatLiteral l = getLiteral(n);
  std::vector<SatLiteral> buffer;
  buffer.push_back(~l);
  for (const Node& arg : n)
  {
    SatLiteral lArg = getLiteral(arg);
    mkClause(l, ~lArg);
    buffer.push_back(lArg);
  }
  mkClause(buffer.size(), buffer.data());
}

void PropCore::mkImpliesCnstr(TNode n)
{
  SatLiteral l = getLiteral(n);
  std::vector<SatLiteral> buffer;
  buffer.push_back(~l);
  SatLiteral lArg1 = getLiteral(n[0]);
  mkClause(l, lArg1);
  buffer.push_back(~lArg1);
  SatLiteral lArg2 = getLiteral(n[1]);
  mkClause(l, ~lArg2);
  buffer.push_back(lArg2);
  mkClause(buffer.size(), buffer.data());
}

void PropCore::mkIffCnstr(TNode n, bool sign)
{
  if (n.getNumChildren() != 2)
  {
    Unreachable() << "eager-e-matching: formula has not been simplified: " << n;
  }
  SatLiteral l = getLiteral(n);
  SatLiteral l1 = getLiteral(n[0]);
  SatLiteral l2 = getLiteral(n[1]);
  if (sign)
  {
    l = ~l;
  }
  mkClause(~l, l1, ~l2);
  mkClause(~l, ~l1, l2);
  mkClause(l, l1, l2);
  mkClause(l, ~l1, ~l2);
}

void PropCore::mkIteCnstr(TNode n)
{
  SatLiteral l = getLiteral(n);
  SatLiteral l1 = getLiteral(n[0]);
  SatLiteral l2 = getLiteral(n[1]);
  SatLiteral l3 = getLiteral(n[2]);
  mkClause(~l, ~l1, l2);
  mkClause(~l, l1, l3);
  mkClause(l, ~l1, ~l2);
  mkClause(l, l1, ~l3);
}

// ----------------------------------------------------------------- relevancy

void PropCore::notifyRelevant(TNode n)
{
  if (bInternalized(n))
  {
    SatVariable v = getBoolVar(n);
    BoolVarData& d = getBdata(v);
    // An assigned atom reaches the theory side once it is relevant.
    if (d.isAtom())
    {
      SatValue val = getAssignment(v);
      if (val != SAT_VALUE_UNKNOWN)
      {
        d_ctx.enqueueAtom(SatLiteral(v, val == SAT_VALUE_FALSE));
      }
    }
  }
  d_ctx.notifyRelevant(n);
}

void PropCore::propagateRelevancy(size_t qhead)
{
  size_t sz = d_assignedLiterals.size();
  while (qhead < sz)
  {
    SatLiteral l = d_assignedLiterals[qhead];
    Assert(getAssignment(l) == SAT_VALUE_TRUE);
    qhead++;
    SatVariable var = l.getSatVariable();
    TNode n = boolVar2Expr(var);
    d_relevancyPropagator->notifyAssigned(n, !l.isNegated());
  }
  d_relevancyPropagator->propagate();
}

// -------------------------------------------------------------------- scopes

uint32_t PropCore::getScopeLevel() const
{
  return d_ctx.getTrailStack().getScopeLevel();
}

void PropCore::notifyPopped()
{
  d_conflict = false;
  // The literals still assigned were propagated in the scopes that remain,
  // since nothing may be pending when a scope is pushed (see prop_core.h).
  d_qhead = d_assignedLiterals.size();
  size_t numCollect = d_retiredClauses.size();
  if (numCollect > 1000)
  {
    // For a large batch it is cheaper to mark everything deleted first and
    // then sweep the affected watch lists once.
    std::vector<bool> watches(d_watches.size(), false);
    for (Clause* c : d_retiredClauses)
    {
      c->markAsDeleted();
      watches[(~c->getLiteral(0)).toInt()] = true;
      watches[(~c->getLiteral(1)).toInt()] = true;
    }
    for (size_t w = 0, sz = d_watches.size(); w < sz; ++w)
    {
      if (watches[w])
      {
        d_watches[w].removeDeleted();
      }
    }
    for (Clause* c : d_retiredClauses)
    {
      delete c;
    }
    d_stats.d_numDelClause += numCollect;
  }
  else
  {
    for (Clause* c : d_retiredClauses)
    {
      delClause(c);
    }
  }
  d_retiredClauses.clear();
}

bool PropCore::hasPendingPropagation() const
{
  return d_qhead != d_assignedLiterals.size()
         || d_relevancyPropagator->canPropagate();
}

// ----------------------------------------------------------- the Boolean core

void PropCore::assignCore(SatLiteral l)
{
  d_assignedLiterals.push_back(l);
  d_assignment[l.toInt()] = SAT_VALUE_TRUE;
  d_assignment[(~l).toInt()] = SAT_VALUE_FALSE;
  const BoolVarData& d = getBdata(l.getSatVariable());
  d_stats.d_numAssignments++;
  if (d.isAtom() && isRelevant(boolVar2Expr(l.getSatVariable())))
  {
    d_ctx.enqueueAtom(l);
  }
}

bool PropCore::bcp()
{
  Assert(!inconsistent());
  while (d_qhead < d_assignedLiterals.size())
  {
    if (resourceManager()->out())
    {
      // the search is out of resources, see SmtContext::getCancelFlag
      return true;
    }
    SatLiteral l = d_assignedLiterals[d_qhead];
    Assert(getAssignment(l) == SAT_VALUE_TRUE);
    d_qhead++;
    SatLiteral notL = ~l;
    Assert(getAssignment(notL) == SAT_VALUE_FALSE);
    WatchList& w = d_watches[l.toInt()];
    // binary clause propagation, the most recent watch first, as in Z3
    const std::vector<SatLiteral>& lits = w.getLiterals();
    for (auto bit = lits.rbegin(), bend = lits.rend(); bit != bend; ++bit)
    {
      SatLiteral l2 = *bit;
      switch (getAssignment(l2))
      {
        case SAT_VALUE_FALSE:
          d_stats.d_numBinPropagations++;
          setConflict();
          return false;
        case SAT_VALUE_UNKNOWN:
          d_stats.d_numBinPropagations++;
          assignCore(l2);
          break;
        case SAT_VALUE_TRUE: break;
      }
    }

    // non-binary clause propagation
    WatchList::ClauseIterator it = w.beginClause();
    WatchList::ClauseIterator it2 = it;
    WatchList::ClauseIterator end = w.endClause();
    for (; it != end; ++it)
    {
      Clause* cls = *it;
      Assert(cls->getLiteral(0) == notL || cls->getLiteral(1) == notL);
      if (cls->getLiteral(0) == notL)
      {
        cls->setLiteral(0, cls->getLiteral(1));
        cls->setLiteral(1, notL);
      }
      Assert(cls->getLiteral(1) == notL);

      SatLiteral firstLit = cls->getLiteral(0);
      SatValue firstLitVal = getAssignment(firstLit);

      if (firstLitVal == SAT_VALUE_TRUE)
      {
        *it2 = *it;  // the clause is already satisfied, keep it
        it2++;
        continue;
      }
      SatLiteral* it3 = cls->begin() + 2;
      SatLiteral* end3 = cls->end();
      bool foundWatch = false;
      for (; it3 != end3; ++it3)
      {
        if (getAssignment(*it3) != SAT_VALUE_FALSE)
        {
          // Swap *it3 with the literal at position 1; the negation of *it3
          // will watch cls from now on.
          d_watches[(~(*it3)).toInt()].insertClause(cls);
          cls->setLiteral(1, *it3);
          *it3 = notL;
          foundWatch = true;
          break;
        }
      }
      if (foundWatch)
      {
        continue;
      }
      // did not find a watch
      if (firstLitVal == SAT_VALUE_FALSE)
      {
        // CONFLICT: copy the remaining watches
        while (it < end)
        {
          *it2 = *it;
          it2++;
          it++;
        }
        Assert(it2 <= end);
        w.setEndClause(it2);
        setConflict();
        return false;
      }
      // PROPAGATION
      Assert(firstLitVal == SAT_VALUE_UNKNOWN);
      *it2 = *it;
      it2++;  // keep the clause
      d_stats.d_numPropagations++;
      // It is safe to call assignCore instead of assign, since firstLit is
      // unassigned.
      assignCore(firstLit);
    }
    Assert(it2 <= end);
    w.setEndClause(it2);
  }
  return true;
}

SatValue PropCore::getAssignment(TNode n) const
{
  if (isFalseNode(n))
  {
    return SAT_VALUE_FALSE;
  }
  if (n.getKind() == Kind::NOT)
  {
    Assert(bInternalized(n[0]));
    return ~getAssignment(getBoolVarOfId(n[0].getId()));
  }
  Assert(bInternalized(n));
  SatVariable var = getBoolVarOfId(n.getId());
  Assert(var != prop::undefSatVariable);
  return getAssignment(var);
}

SatValue PropCore::findAssignment(TNode n) const
{
  if (n.getKind() == Kind::NOT)
  {
    TNode arg = n[0];
    if (bInternalized(arg))
    {
      return ~getAssignment(getBoolVarOfId(arg.getId()));
    }
    if (isFalseNode(arg))
    {
      return SAT_VALUE_TRUE;
    }
    if (isTrueNode(arg))
    {
      return SAT_VALUE_FALSE;
    }
    return SAT_VALUE_UNKNOWN;
  }
  if (bInternalized(n))
  {
    return getAssignment(n);
  }
  if (isFalseNode(n))
  {
    return SAT_VALUE_FALSE;
  }
  if (isTrueNode(n))
  {
    return SAT_VALUE_TRUE;
  }
  return SAT_VALUE_UNKNOWN;
}

SatLiteral PropCore::getLiteral(TNode n) const
{
  if (n.getKind() == Kind::NOT)
  {
    return ~getLiteral(n[0]);
  }
  if (isTrueNode(n))
  {
    return s_trueLiteral;
  }
  if (isFalseNode(n))
  {
    return s_falseLiteral;
  }
  Assert(bInternalized(n));
  return SatLiteral(getBoolVar(n), false);
}

void PropCore::removeWatchLiteral(Clause* cls, size_t idx)
{
  d_watches[(~cls->getLiteral(idx)).toInt()].removeClause(cls);
}

void PropCore::delClause(Clause* cls)
{
  // only the batch in notifyPopped marks clauses deleted, and deletes them
  // itself
  Assert(!cls->deleted());
  removeWatchLiteral(cls, 0);
  removeWatchLiteral(cls, 1);
  delete cls;
  d_stats.d_numDelClause++;
}

void PropCore::unassign(SatLiteral l)
{
  d_assignment[l.toInt()] = SAT_VALUE_UNKNOWN;
  d_assignment[(~l).toInt()] = SAT_VALUE_UNKNOWN;
}

SatVariable PropCore::mkBoolVar(TNode n)
{
  Assert(!bInternalized(n));
  size_t id = n.getId();
  SatVariable v = static_cast<SatVariable>(d_bInternalizedStack.size());
  setBoolVar(id, v);
  if (d_bdata.size() < v + 1)
  {
    d_bdata.resize(v + 1, BoolVarData());
  }
  if (d_boolVar2Expr.size() < v + 1)
  {
    d_boolVar2Expr.resize(v + 1, Node::null());
  }
  d_boolVar2Expr[v] = n;

  SatLiteral l(v, false);
  SatLiteral notL(v, true);
  size_t aux = std::max(l.toInt(), notL.toInt()) + 1;
  if (d_assignment.size() < aux)
  {
    d_assignment.resize(aux, SAT_VALUE_UNKNOWN);
  }
  d_assignment[l.toInt()] = SAT_VALUE_UNKNOWN;
  d_assignment[notL.toInt()] = SAT_VALUE_UNKNOWN;
  if (d_watches.size() < aux)
  {
    d_watches.resize(aux);
  }
  Assert(d_assignment.size() == d_watches.size());
  d_watches[l.toInt()].reset();
  d_watches[notL.toInt()].reset();
  // record the level at which the variable was internalized
  d_bdata[v].init(getScopeLevel());
  d_bInternalizedStack.push_back(n);
  d_ctx.getTrailStack().pushPtr(&d_mkBoolVarTrail);
  d_stats.d_numMkBoolVar++;
  return v;
}

void PropCore::undoMkBoolVar()
{
  Assert(!d_bInternalizedStack.empty());
  d_stats.d_numDelBoolVar++;
  Node n = d_bInternalizedStack.back();
  size_t nId = n.getId();
  SatVariable v = getBoolVarOfId(nId);
  d_boolVar2Expr[v] = Node::null();
  d_ctx.notifyBoolVarDeleted(n);
  setBoolVar(nId, prop::undefSatVariable);
  d_bInternalizedStack.pop_back();
}

bool PropCore::simplifyAuxClauseLiterals(size_t& numLits, SatLiteral* lits)
{
  // Simplify the literals of a transient (auxiliary) clause using the current
  // assignment, which is safe because such clauses are deleted on
  // backtracking. Duplicates and false literals are removed; the clause is
  // reported as equivalent to true (by returning false) if it contains a true
  // literal or both l and ~l.
  std::sort(lits, lits + numLits);
  SatLiteral prev = prop::undefSatLiteral;
  size_t j = 0;
  for (size_t i = 0; i < numLits; ++i)
  {
    SatLiteral curr = lits[i];
    switch (getAssignment(curr))
    {
      case SAT_VALUE_FALSE: prev = curr; break;  // ignore the literal
      case SAT_VALUE_UNKNOWN:
        if (curr == ~prev)
        {
          return false;  // the clause is equivalent to true
        }
        if (curr != prev)
        {
          prev = curr;
          if (i != j)
          {
            lits[j] = lits[i];
          }
          j++;
        }
        break;
      case SAT_VALUE_TRUE: return false;  // the clause is equivalent to true
    }
  }
  numLits = j;
  return true;
}

bool PropCore::useBinaryClauseOpt(SatLiteral l1, SatLiteral l2) const
{
  // A binary clause is kept only in the watch lists, which backtracking does
  // not undo, so only one made at the base level over variables of the base
  // level can be.
  if (getScopeLevel() > 0)
  {
    return false;
  }
  if (getInternLevel(l1.getSatVariable()) > 0)
  {
    return false;
  }
  if (getInternLevel(l2.getSatVariable()) > 0)
  {
    return false;
  }
  return true;
}

void PropCore::addWatchLiteral(Clause* cls, size_t idx)
{
  Assert(idx == 0 || idx == 1);
  SatLiteral l = cls->getLiteral(idx);
  d_watches[(~l).toInt()].insertClause(cls);
}

void PropCore::mkClause(size_t numLits, SatLiteral* lits)
{
  // the literals are unassigned once simplified
  if (!simplifyAuxClauseLiterals(numLits, lits))
  {
    return;  // the clause is equivalent to true
  }
  // as in Z3, this counts the units and the empty clause too
  d_stats.d_numMkLits += numLits;

  switch (numLits)
  {
    case 0:
      setConflict();
      Assert(inconsistent());
      return;
    case 1: assign(lits[0]); return;
    case 2:
      if (useBinaryClauseOpt(lits[0], lits[1]))
      {
        SatLiteral l1 = lits[0];
        SatLiteral l2 = lits[1];
        d_watches[(~l1).toInt()].insertLiteral(l2);
        d_watches[(~l2).toInt()].insertLiteral(l1);
        d_stats.d_numMkBinClause++;
        return;
      }
      CVC5_FALLTHROUGH;
    default:
    {
      d_stats.d_numMkClause++;
      Clause* cls = new Clause(numLits, lits);
      d_auxClauses.push_back(cls);
      addWatchLiteral(cls, 0);
      addWatchLiteral(cls, 1);
    }
  }
}

// ------------------------------------------------------------------ host mode

bool PropCore::hostAssign(SatLiteral l)
{
  switch (getAssignment(l))
  {
    // this side derived l before the host asserted it
    case SAT_VALUE_TRUE: return true;
    case SAT_VALUE_UNKNOWN: assign(l); return true;
    // this side derived ~l, which the host contradicts
    case SAT_VALUE_FALSE: return false;
  }
  return true;
}

}  // namespace theory::quantifiers::eager
}  // namespace cvc5::internal
