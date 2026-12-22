/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Rewrite database proof reconstructor
 */

#include "rewriter/rewrite_db_proof_cons.h"

#include "expr/aci_norm.h"
#include "expr/algorithm/flatten.h"
#include "expr/node_algorithm.h"
#include "options/proof_options.h"
#include "options/strings_options.h"
#include "proof/proof_node_algorithm.h"
#include "rewriter/rewrite_db_term_process.h"
#include "smt/env.h"
#include "theory/arith/arith_poly_norm.h"
#include "theory/builtin/proof_checker.h"
#include "theory/rewriter.h"
#include "util/bitvector.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace rewriter {

// fixed point limit set to 1000
size_t RewriteDbProofCons::s_fixedPointLimit = 1000;

RewriteDbProofCons::RewriteDbProofCons(Env& env, RewriteDb* db)
    : EnvObj(env),
      d_notify(*this),
      d_trrc(env),
      d_rdnc(nodeManager(), true),
      d_iofnc(nodeManager()),
      d_currFold(false),
      d_db(db),
      d_eval(nullptr, options().strings.stringsAlphaCard),
      d_currRecLimit(0),
      d_currStepLimit(0),
      d_currFailResource(false),
      d_currFixedPointId(ProofRewriteRule::NONE),
      d_statTotalInputs(
          statisticsRegistry().registerInt("RewriteDbProofCons::totalInputs")),
      d_statTotalAttempts(statisticsRegistry().registerInt(
          "RewriteDbProofCons::totalAttempts")),
      d_statTotalInputSuccess(statisticsRegistry().registerInt(
          "RewriteDbProofCons::totalInputSuccess"))
{
  NodeManager* nm = nodeManager();
  d_true = nm->mkConst(true);
}

bool RewriteDbProofCons::prove(CDProof* cdp,
                               const Node& a,
                               const Node& b,
                               int64_t recLimit,
                               int64_t stepLimit,
                               TheoryRewriteMode tmode)
{
  // clear the proof caches
  d_pcache.clear();
  // clear the evaluate cache
  d_evalCache.clear();
  ++d_statTotalInputs;
  if (proveInternal(cdp, a, b, recLimit, stepLimit, tmode))
  {
    return true;
  }
  // As a last resort, if b is not in rewritten form but a and b have the same
  // rewritten form r, we prove a = r and b = r. This handles cases where the
  // right hand side of a rewrite is not in rewritten form, e.g. an arithmetic
  // sum whose summands are ordered based on node identifiers that have since
  // changed. Note this does not recurse further since r is in rewritten form.
  Node r = rewrite(b);
  if (r == b || rewrite(a) != r)
  {
    return false;
  }
  Trace("rpc") << "...try via rewritten form " << r << std::endl;
  Node eqa = a.eqNode(r);
  Node eqb = b.eqNode(r);
  if ((a != r && !proveInternal(cdp, a, r, recLimit, stepLimit, tmode))
      || !proveInternal(cdp, b, r, recLimit, stepLimit, tmode))
  {
    Trace("rpc") << "...fail (via rewritten form)" << std::endl;
    return false;
  }
  Node eqbs = r.eqNode(b);
  cdp->addStep(eqbs, ProofRule::SYMM, {eqb}, {});
  if (a != r)
  {
    cdp->addStep(a.eqNode(b), ProofRule::TRANS, {eqa, eqbs}, {});
  }
  Trace("rpc") << "...success (via rewritten form)" << std::endl;
  return true;
}

bool RewriteDbProofCons::proveInternal(CDProof* cdp,
                                       const Node& a,
                                       const Node& b,
                                       int64_t recLimit,
                                       int64_t stepLimit,
                                       TheoryRewriteMode tmode)
{
  d_tmode = tmode;
  Node eq = a.eqNode(b);
  Trace("rpc") << "RewriteDbProofCons::prove: " << a << " == " << b << ", mode "
               << tmode << std::endl;
  // As a heuristic, always apply CONG if we are an equality between two
  // binder terms with the same quantifier prefix or ALPHA_EQUIV if they have
  // a different prefix whose types are the same.
  if (a.isClosure())
  {
    // Note we apply this to fixed point, which should only occur at most 2
    // times (first ALPHA_EQUIV, then CONG).
    Node eqp;
    do
    {
      eqp = preprocessClosureEq(cdp, eq[0], eq[1]);
      if (!eqp.isNull())
      {
        eq = eqp;
        Trace("rpc") << "- closure-preprocess to " << eq[0] << " == " << eq[1]
                     << std::endl;
      }
      else
      {
        Trace("rpc") << "...does not closure-preprocess" << std::endl;
      }
    } while (!eqp.isNull() && eqp[0].isClosure());
  }
  bool success = false;
  // first try unconverted
  Node eqi;
  if (proveEqStratified(cdp, eq, eq, recLimit, stepLimit, tmode))
  {
    success = true;
  }
  else
  {
    eqi = d_rdnc.convert(eq);
    // if converter didn't make a difference, don't try to prove again
    if (eqi != eq)
    {
      Trace("rpc-debug") << "...now try converted" << std::endl;
      if (proveEqStratified(cdp, eq, eqi, recLimit, stepLimit, tmode))
      {
        success = true;
      }
    }
    else
    {
      Trace("rpc-debug") << "...do not try converted, did not change"
                         << std::endl;
    }
  }
  if (!success)
  {
    // Now try the "post-prove" method as a last resort. We try the unconverted
    // then the converted form of eq, if applicable.
    if (d_trrc.postProve(cdp, eq[0], eq[1], tmode))
    {
      Trace("rpc") << "...success (post-prove basic)" << std::endl;
      success = true;
    }
    else if (eqi != eq)
    {
      // note we run this on the folded form of eqi, which is the form of terms
      // used in proofs
      Node eqif = fold(eqi);
      if (eqif != eq && d_trrc.postProve(cdp, eqif[0], eqif[1], tmode))
      {
        Trace("rpc") << "...success (post-prove basic)" << std::endl;
        d_trrc.ensureProofForEncodeTransform(cdp, eq, eqif);
        success = true;
      }
    }
    if (!success)
    {
      Trace("rpc") << "...fail" << std::endl;
    }
  }
  else
  {
    Trace("rpc") << "...success" << std::endl;
  }
  return success;
}

bool RewriteDbProofCons::proveEqStratified(CDProof* cdp,
                                           const Node& eq,
                                           const Node& eqi,
                                           int64_t recLimit,
                                           int64_t stepLimit,
                                           TheoryRewriteMode tmode)
{
  // Determine whether the search below may involve indexed operators that were
  // lifted to APPLY_INDEXED_SYMBOLIC. If so, the proof we construct is for the
  // folded form of eqi, which is the form of terms used in proofs. Note that
  // lifting is the only way such terms are introduced, hence we do not have to
  // traverse eqi when it is the (unconverted) input equality. Note also that
  // this flag may additionally be set during the search below, if a RARE rule
  // that mentions an indexed operator is applied.
  d_currFold =
      (eq != eqi) && IndexedOpFoldNodeConverter::hasIndexedSymbolic(eqi);
  bool success = false;
  // first, try the basic utility, which is run on the folded form of eqi
  Node eqif = fold(eqi);
  if (d_trrc.prove(cdp, eqif[0], eqif[1], tmode))
  {
    Trace("rpc") << "...success (basic)" << std::endl;
    success = true;
  }
  else
  {
    // prove the equality
    for (int64_t i = 0; i <= recLimit; i++)
    {
      Trace("rpc-debug") << "* Try recursion depth " << i << std::endl;
      if (proveEq(cdp, eqi, i, stepLimit))
      {
        Trace("rpc") << "...success" << std::endl;
        success = true;
        break;
      }
      else if (!d_currFailResource)
      {
        Trace("rpc-debug") << "...fail independent of depth (" << i << ")"
                           << std::endl;
        // if it was not due to a resource limit, we know that we will always
        // fail at higher recursion limit, so we abort here for the sake of
        // performance.
        break;
      }
    }
  }
  if (success)
  {
    // recompute, since the search above may have introduced indexed operators
    eqif = fold(eqi);
    // if eqi was converted, update the proof to account for this
    if (eq != eqif)
    {
      d_trrc.ensureProofForEncodeTransform(cdp, eq, eqif);
    }
    return true;
  }
  return false;
}

Node RewriteDbProofCons::preprocessClosureEq(CDProof* cdp,
                                             const Node& a,
                                             const Node& b)
{
  // if it is a single step rewrite, do not preprocess
  theory::Rewriter* rr = d_env.getRewriter();
  ProofRewriteRule prid = rr->findRule(a, b, theory::TheoryRewriteCtx::PRE_DSL);
  if (prid != ProofRewriteRule::NONE)
  {
    // a simple theory rewrite happens to solve it, do not continue
    return Node::null();
  }
  // Ensure patterns are removed by calling d_rdnc postConvert (single step),
  // which also ensures differences e.g. LAMBDA vs FUNCTION_ARRAY_CONST are
  // resolved. We do not apply convert recursively here.
  Node ai = d_rdnc.postConvert(a);
  Node bi = d_rdnc.postConvert(b);
  // The kinds must match.
  if (ai.getKind() != bi.getKind())
  {
    return Node::null();
  }
  // only apply this to standard binders (those with 2 children)
  if (ai.getNumChildren() != 2 || bi.getNumChildren() != 2)
  {
    return Node::null();
  }
  Node eq;
  Node eqConv = ai.eqNode(bi);
  if ((ai != a || bi != b)
      && rr->findRule(ai, bi, theory::TheoryRewriteCtx::PRE_DSL)
             != ProofRewriteRule::NONE)
  {
    // If the conversion above (e.g. removing patterns) results in an equality
    // that is solved by a simple theory rewrite, it remains to prove the
    // converted equality. For example, this is the case for variable
    // elimination on a quantified formula with patterns, where we should not
    // e.g. remove unused variables, which may be used in the pattern only.
    eq = eqConv;
  }
  else if (ai[0] == bi[0])
  {
    std::vector<Node> cargs;
    ProofRule cr = expr::getCongRule(ai, cargs);
    // remains to prove their bodies are equal
    eq = ai[1].eqNode(bi[1]);
    cdp->addStep(eqConv, cr, {eq}, cargs);
  }
  else if (ai[0].getNumChildren() == bi[0].getNumChildren())
  {
    size_t nchild = ai[0].getNumChildren();
    std::vector<Node> vars;
    std::vector<Node> subs;
    std::unordered_set<Node> uvars;
    for (size_t i = 0; i < nchild; i++)
    {
      // rare corner case: don't use if duplicate variables
      if (!uvars.insert(ai[0][i]).second)
      {
        return Node::null();
      }
      if (ai[0][i] != bi[0][i])
      {
        if (!CVC5_EQUAL(ai[0][i].getType(), bi[0][i].getType()))
        {
          return Node::null();
        }
        vars.emplace_back(ai[0][i]);
        subs.emplace_back(bi[0][i]);
      }
    }
    if (vars.empty())
    {
      return Node::null();
    }
    NodeManager* nm = nodeManager();
    std::vector<Node> aeArgs;
    aeArgs.push_back(ai);
    aeArgs.push_back(nm->mkNode(Kind::SEXPR, vars));
    aeArgs.push_back(nm->mkNode(Kind::SEXPR, subs));
    ProofChecker* pc = d_env.getProofNodeManager()->getChecker();
    Node res = pc->checkDebug(ProofRule::ALPHA_EQUIV, {}, aeArgs);
    if (!res.isNull())
    {
      Assert(res.getKind() == Kind::EQUAL);
      cdp->addStep(res, ProofRule::ALPHA_EQUIV, {}, aeArgs);
      // Remains to prove that the result of applying alpha equivalence to the
      // left hand side is equal to the right hand side. This may be a
      // reflexive equality when ALPHA_EQUIV alone suffices. Note that when this
      // occurs eq is not a free assumption in cdp. Proof generation will
      // easily succeed in proving eq by REFL, but this will not be used
      // in the final proof.
      eq = res[1].eqNode(bi);
      if (res != eqConv)
      {
        cdp->addStep(eqConv, ProofRule::TRANS, {res, eq}, {});
      }
    }
    else
    {
      return Node::null();
    }
  }
  else if (ai[0].getNumChildren() > bi[0].getNumChildren())
  {
    // maybe unused variables on the left hand side
    Node aiu = rr->rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, ai);
    if (!aiu.isNull())
    {
      Assert(aiu != ai);
      Node eqq = ai.eqNode(aiu);
      cdp->addTheoryRewriteStep(eqq, ProofRewriteRule::QUANT_UNUSED_VARS);
      // remains to prove the result of removing variables is equal to
      // the right hand side.
      eq = aiu.eqNode(bi);
      cdp->addStep(eqConv, ProofRule::TRANS, {eqq, eq}, {});
      // The right hand side may also have unused variables, e.g. if it was
      // obtained by removing only some of the unused variables of the left
      // hand side, as the quantifiers rewriter does when a variable occurs
      // only in a pattern. If removing them gives the same formula, prove eq
      // by QUANT_UNUSED_VARS and symmetry.
      Node biu = rr->rewriteViaRule(ProofRewriteRule::QUANT_UNUSED_VARS, bi);
      if (biu == aiu)
      {
        Node eqqb = bi.eqNode(biu);
        cdp->addTheoryRewriteStep(eqqb, ProofRewriteRule::QUANT_UNUSED_VARS);
        cdp->addStep(eq, ProofRule::SYMM, {eqqb}, {});
        // nothing remains to prove
        eq = aiu.eqNode(aiu);
      }
    }
    else
    {
      return Node::null();
    }
  }
  else
  {
    return Node::null();
  }
  std::vector<Node> transEq;
  if (ai != a)
  {
    Node aeq = a.eqNode(ai);
    cdp->addStep(aeq, ProofRule::ENCODE_EQ_INTRO, {}, {a});
    transEq.push_back(aeq);
  }
  transEq.push_back(eqConv);
  if (bi != b)
  {
    Node beq = b.eqNode(bi);
    cdp->addStep(beq, ProofRule::ENCODE_EQ_INTRO, {}, {b});
    Node beqs = bi.eqNode(b);
    cdp->addStep(beqs, ProofRule::SYMM, {beq}, {});
    transEq.push_back(beqs);
  }
  if (transEq.size() > 1)
  {
    Node eqo = a.eqNode(b);
    cdp->addStep(eqo, ProofRule::TRANS, transEq, {});
  }
  return eq;
}

bool RewriteDbProofCons::proveEq(CDProof* cdp,
                                 const Node& eqi,
                                 int64_t recLimit,
                                 int64_t stepLimit)
{
  // add one to recursion limit, since it is decremented whenever we
  // initiate the getMatches routine.
  d_currRecLimit = recLimit + 1;
  d_currStepLimit = stepLimit;
  d_currFailResource = false;
  RewriteProofStatus id;
  if (!proveInternalBase(eqi, id))
  {
    Trace("rpc-debug") << "- prove internal" << std::endl;
    // Otherwise, we call the main prove internal method, which recurisvely
    // tries to find a matched conclusion whose conditions can be proven
    id = proveInternal(eqi);
    Trace("rpc-debug") << "- finished prove internal" << std::endl;
  }
  // if a proof was provided, fill it in
  if (id != RewriteProofStatus::FAIL && cdp != nullptr)
  {
    ++d_statTotalInputSuccess;
    Trace("rpc-debug") << "- ensure proof" << std::endl;
    if (!ensureProofInternal(cdp, eqi))
    {
      Trace("rpc-debug") << "- failed to ensure proof" << std::endl;
      return false;
    }
    AlwaysAssert(cdp->hasStep(fold(eqi))) << eqi;
    Trace("rpc-debug") << "- finish ensure proof" << std::endl;
    return true;
  }
  return false;
}

RewriteProofStatus RewriteDbProofCons::proveInternal(const Node& eqi)
{
  d_currProving.insert(eqi);
  ++d_statTotalAttempts;
  // eqi should not hold trivially and should not be cached
  Trace("rpc-debug2") << "proveInternal " << eqi << std::endl;
  // Otherwise, call the get matches routine. This will call notifyMatch below
  // for each matching rewrite rule conclusion in the database
  // decrease the recursion depth
  Assert(eqi.getKind() == Kind::EQUAL);
  // first, try congruence if possible, which does not count towards recursion
  // limit.
  RewriteProofStatus retId = proveInternalViaStrategy(eqi);
  d_currProving.erase(eqi);
  return retId;
}

RewriteProofStatus RewriteDbProofCons::proveInternalViaStrategy(const Node& eqi)
{
  Assert(eqi.getKind() == Kind::EQUAL);
  if (proveWithRule(RewriteProofStatus::CONG, eqi, {}, {}, false, false, true))
  {
    Trace("rpc-debug2") << "...proved via congruence" << std::endl;
    return RewriteProofStatus::CONG;
  }
  if (proveWithRule(
          RewriteProofStatus::CONG_EVAL, eqi, {}, {}, false, false, true))
  {
    Trace("rpc-debug2") << "...proved via congruence + evaluation" << std::endl;
    return RewriteProofStatus::CONG_EVAL;
  }
  // maybe by absorb?
  if (proveWithRule(
          RewriteProofStatus::ABSORB, eqi, {}, {}, false, false, true))
  {
    return RewriteProofStatus::ABSORB;
  }
  // standard normalization
  if (proveWithRule(
          RewriteProofStatus::ACI_NORM, eqi, {}, {}, false, false, true))
  {
    return RewriteProofStatus::ACI_NORM;
  }
  // if arithmetic, maybe holds by arithmetic normalization?
  if (proveWithRule(
          RewriteProofStatus::ARITH_POLY_NORM, eqi, {}, {}, false, false, true))
  {
    return RewriteProofStatus::ARITH_POLY_NORM;
  }
  // flattening
  if (proveWithRule(
          RewriteProofStatus::FLATTEN, eqi, {}, {}, false, false, true))
  {
    return RewriteProofStatus::FLATTEN;
  }
  // Maybe holds via a THEORY_REWRITE that has been marked with
  // TheoryRewriteCtx::DSL_SUBCALL.
  if (d_tmode == TheoryRewriteMode::STANDARD)
  {
    if (proveWithRule(RewriteProofStatus::THEORY_REWRITE,
                      eqi,
                      {},
                      {},
                      false,
                      false,
                      true))
    {
      return RewriteProofStatus::THEORY_REWRITE;
    }
  }
  Trace("rpc-debug2") << "...not proved via builtin tactic" << std::endl;
  Node prevTarget = d_target;
  d_target = eqi;
  d_db->getMatches(eqi[0], &d_notify);
  d_target = prevTarget;
  // check if we determined the proof in the above call, which is the case
  // if we succeeded, or we are already marked as a failure at a lower depth.
  std::unordered_map<Node, ProvenInfo>::iterator it = d_pcache.find(eqi);
  if (it != d_pcache.end())
  {
    if (it->second.d_id != RewriteProofStatus::FAIL)
    {
      return it->second.d_id;
    }
    else if (it->second.d_failMaxDepth == -1)
    {
      return it->second.d_id;
    }
    else if (d_currRecLimit <= it->second.d_failMaxDepth)
    {
      d_currFailResource = true;
      return it->second.d_id;
    }
  }
  // if target is (= (= t1 t2) true), maybe try showing (= t1 t2); otherwise
  // try showing (= target true)
  RewriteProofStatus eqTrueId = eqi[1] == d_true
                                    ? RewriteProofStatus::TRUE_INTRO
                                    : RewriteProofStatus::TRUE_ELIM;
  if (proveWithRule(eqTrueId, eqi, {}, {}, false, false, true))
  {
    Trace("rpc-debug2") << "...proved via " << eqTrueId << std::endl;
    return eqTrueId;
  }
  Trace("rpc-fail") << "FAIL: cannot prove " << eqi[0] << " == " << eqi[1]
                    << std::endl;
  // store failure, and its maximum depth
  ProvenInfo& pi = d_pcache[eqi];
  pi.d_id = RewriteProofStatus::FAIL;
  pi.d_failMaxDepth = d_currRecLimit;
  return RewriteProofStatus::FAIL;
}

bool RewriteDbProofCons::notifyMatch(const Node& s,
                                     const Node& n,
                                     std::vector<Node>& vars,
                                     std::vector<Node>& subs)
{
  // if we reach our step limit, do not continue trying
  Trace("rpc-debug2") << "[steps remaining: " << d_currStepLimit << "]"
                      << std::endl;
  Trace("rpc-debug2") << "notifyMatch: " << s << " from " << n << " via "
                      << vars << " -> " << subs << std::endl;
  Assert(d_target.getKind() == Kind::EQUAL);
  Assert(s.getType().isComparableTo(n.getType()));
  Assert(vars.size() == subs.size());
  if (d_currFixedPointId != ProofRewriteRule::NONE)
  {
    Trace("rpc-debug2") << "Part of fixed point for rule " << d_currFixedPointId
                        << std::endl;
    const RewriteProofRule& rpr = d_db->getRule(d_currFixedPointId);
    // get the conclusion
    Node target = rpr.getConclusion(true);
    // apply substitution, which may notice vars may be out of order wrt rule
    // var list
    target = expr::narySubstitute(target, vars, subs);
    // it may be impossible to construct the conclusion due to null terminators
    // for approximate types, return false in this case
    if (target.isNull())
    {
      // note that we return false here, indicating that we don't want any
      // more matches, since we have failed for the current fixed point rule.
      return false;
    }
    // We now prove with the given rule. this should only fail if there are
    // conditions on the rule which fail. Notice we never allow recursion here.
    // We also don't permit inflection matching (which regardless should not
    // apply).
    if (proveWithRule(RewriteProofStatus::DSL,
                      target,
                      vars,
                      subs,
                      false,
                      false,
                      false,
                      d_currFixedPointId))
    {
      // successfully proved, store in temporary variable
      d_currFixedPointConc = target;
      d_currFixedPointSubs = subs;
    }
    // regardless, no further matches, due to semantics of fixed point which
    // limits to first match
    return false;
  }
  Assert(d_target[0] == s);
  bool recurse = d_currRecLimit > 0;
  // get the rule identifiers for the conclusion
  const std::vector<ProofRewriteRule>& ids = d_db->getRuleIdsForHead(n);
  Assert(!ids.empty());
  // check each rule instance, succeed if one proves
  for (ProofRewriteRule id : ids)
  {
    // try to prove target with the current rule, using inflection matching
    // and fixed point semantics
    if (proveWithRule(RewriteProofStatus::DSL,
                      d_target,
                      vars,
                      subs,
                      true,
                      true,
                      recurse,
                      id))
    {
      // if successful, we do not want to be notified of further matches
      // and return false here.
      return false;
    }
    // notice that we do not cache a failure here since we only know that the
    // current rule was not able to prove the current target
  }
  // want to keep getting notify calls
  return true;
}

bool RewriteDbProofCons::proveWithRule(RewriteProofStatus id,
                                       const Node& target,
                                       const std::vector<Node>& vars,
                                       const std::vector<Node>& subs,
                                       bool doInflectMatch,
                                       bool doFixedPoint,
                                       bool doRecurse,
                                       ProofRewriteRule r)
{
  Assert(!target.isNull() && target.getKind() == Kind::EQUAL)
      << "Unknown " << target << " with rule " << id << " " << r << std::endl;
  Trace("rpc-debug2") << "Check rule "
                      << (id == RewriteProofStatus::DSL ? toString(r)
                                                        : toString(id))
                      << std::endl;
  std::vector<Node> vcs;
  // the implied substitution if we have a rule with free variables on RHS
  std::vector<Node> impliedVs;
  std::vector<Node> impliedSs;
  Node transEq;
  ProvenInfo pic;
  // whether we require decrementing the recursion limit to apply this rule
  bool decRecLimit = true;
  if (id == RewriteProofStatus::CONG)
  {
    size_t nchild = target[0].getNumChildren();
    if (nchild == 0 || nchild != target[1].getNumChildren()
        || target[0].getOperator() != target[1].getOperator())
    {
      // cannot show congruence between different operators
      return false;
    }
    pic.d_id = id;
    for (size_t i = 0; i < nchild; i++)
    {
      // for closures, their first argument (the bound variable list) must be
      // equivalent, and should not be given as a child proof.
      if (i == 0 && target[0].isClosure())
      {
        if (target[0][0] != target[1][0])
        {
          return false;
        }
        continue;
      }
      if (!target[0][i].getType().isComparableTo(target[1][i].getType()))
      {
        // type error on children (required for certain polymorphic operators)
        return false;
      }
      Node eq = target[0][i].eqNode(target[1][i]);
      vcs.push_back(eq);
      pic.d_vars.push_back(eq);
    }
    // congruence (f(a) = f(b)) <= (a = b) is treated as a "propagation", i.e.
    // it does not require decrementing the recursion limit, as a heuristic.
    decRecLimit = false;
  }
  else if (id == RewriteProofStatus::CONG_EVAL)
  {
    size_t nchild = target[0].getNumChildren();
    // evaluate the right hand side
    Node r2 = doEvaluate(target[1]);
    if (nchild == 0 || r2.isNull())
    {
      return false;
    }
    Node rr1 = rewriteConcrete(target[0]);
    if (rr1 != r2)
    {
      return false;
    }
    pic.d_id = id;
    // if all children rewrite to a constant, try proving equalities
    // on those children
    std::vector<Node> rchildren;
    for (size_t i = 0; i < nchild; i++)
    {
      Node rr = rewriteConcrete(target[0][i]);
      if (!rr.isConst())
      {
        return false;
      }
      Node eq = target[0][i].eqNode(rr);
      vcs.push_back(eq);
      pic.d_vars.push_back(eq);
      rchildren.push_back(rr);
    }
    // must check if it truly evaluates. This can fail if the evaluator does
    // not support constant folding for the operator in question, which is the
    // case e.g. for operators that return regular expressions, datatypes,
    // sequences, sets.
    if (target[0].getMetaKind() == metakind::PARAMETERIZED)
    {
      rchildren.insert(rchildren.begin(), target[0].getOperator());
    }
    NodeManager* nm = nodeManager();
    Node tappc = nm->mkNode(target[0].getKind(), rchildren);
    if (doEvaluate(tappc) != r2)
    {
      return false;
    }
  }
  else if (id == RewriteProofStatus::TRUE_ELIM)
  {
    if (target[1] == d_true)
    {
      // don't do for equals true, avoids unbounded recursion
      return false;
    }
    pic.d_id = id;
    Node eq = target.eqNode(d_true);
    vcs.push_back(eq);
    pic.d_vars.push_back(eq);
  }
  else if (id == RewriteProofStatus::TRUE_INTRO)
  {
    if (target[1] != d_true || target[0].getKind() != Kind::EQUAL)
    {
      // only works for (= (= t1 t2) true)
      return false;
    }
    pic.d_id = id;
    Node eq = target[0];
    vcs.push_back(eq);
    pic.d_vars.push_back(eq);
    // also treated as a "propagation" heuristic
    decRecLimit = false;
  }
  else if (id == RewriteProofStatus::ABSORB)
  {
    Node zero = expr::getZeroElement(
        nodeManager(), target[0].getKind(), target[0].getType());
    if (zero != target[1])
    {
      return false;
    }
    if (!expr::isAbsorb(target[0], target[1]))
    {
      return false;
    }
    pic.d_id = id;
  }
  else if (id == RewriteProofStatus::ACI_NORM)
  {
    if (!expr::isACINorm(target[0], target[1]))
    {
      return false;
    }
    pic.d_id = id;
  }
  else if (id == RewriteProofStatus::ARITH_POLY_NORM)
  {
    if (target[0].getType().isBoolean())
    {
      Rational rx, ry;
      if (!theory::arith::PolyNorm::isArithPolyNormRel(
              target[0], target[1], rx, ry))
      {
        return false;
      }
      Node premise = theory::arith::PolyNorm::getArithPolyNormRelPremise(
          target[0], target[1], rx, ry);
      ProvenInfo ppremise;
      ppremise.d_id = id;
      d_pcache[premise] = ppremise;
      pic.d_id = id;
      pic.d_vars.push_back(premise);
    }
    else
    {
      if (!theory::arith::PolyNorm::isArithPolyNorm(target[0], target[1]))
      {
        return false;
      }
      pic.d_id = id;
    }
  }
  else if (id == RewriteProofStatus::FLATTEN)
  {
    Node an = doFlatten(target[0]);
    if (an == target[0])
    {
      return false;
    }
    if (an != target[1])
    {
      transEq = an.eqNode(target[1]);
      vcs.push_back(transEq);
    }
    pic.d_id = id;
  }
  else if (id == RewriteProofStatus::THEORY_REWRITE)
  {
    ProofRewriteRule prid = d_env.getRewriter()->findRule(
        target[0], target[1], theory::TheoryRewriteCtx::DSL_SUBCALL);
    if (prid == ProofRewriteRule::NONE)
    {
      return false;
    }
    pic.d_id = id;
    pic.d_dslId = prid;
  }
  else
  {
    Assert(id == RewriteProofStatus::DSL);
    const RewriteProofRule& rpr = d_db->getRule(r);
    // If this rule mentions an indexed operator, its instances must be folded
    // when we construct the proof below, even if the current target does not
    // itself contain one, since the rule may introduce one.
    d_currFold = d_currFold || rpr.hasIndexedOperator();
    // does it conclusion match what we are trying to show?
    Node conc = rpr.getConclusion();
    Assert(conc.getKind() == Kind::EQUAL && target.getKind() == Kind::EQUAL);
    // get rule conclusion, which may incorporate fixed point semantics when
    // doFixedPoint is true. This stores the rule for the conclusion in pic,
    // which is either r or RewriteProofStatus::TRANS.
    Node stgt = getRuleConclusion(rpr, vars, subs, pic, doFixedPoint);
    Trace("rpc-debug2") << "            RHS: " << conc[1] << std::endl;
    Trace("rpc-debug2") << "Substituted RHS: " << stgt << std::endl;
    Trace("rpc-debug2") << "     Target RHS: " << target[1] << std::endl;
    // check if conclusion is null
    if (stgt.isNull())
    {
      // this is likely due to not finding a null terminator for a gradual
      // type term
      Trace("rpc-debug2") << "...fail (no construct conclusion)" << std::endl;
      return false;
    }
    if (expr::hasBoundVar(stgt))
    {
      rpr.getConditionalDefinitions(vars, subs, impliedVs, impliedSs);
      Trace("rpc-debug2") << " Implied definitions: " << impliedVs << " -> "
                          << impliedSs << std::endl;
      if (!impliedVs.empty())
      {
        // evaluate them
        for (Node& s : impliedSs)
        {
          s = evaluate(s, {}, {});
        }
        stgt = expr::narySubstitute(stgt, impliedVs, impliedSs);
        Trace("rpc-debug2") << " Implied definitions (post-eval): " << impliedVs
                            << " -> " << impliedSs << std::endl;
        Trace("rpc-debug2")
            << "Substituted RHS (post-eval): " << stgt << std::endl;
      }
    }
    // inflection substitution, used if conclusion does not exactly match
    std::unordered_map<Node, std::pair<Node, Node>> isubs;
    if (stgt != target[1])
    {
      if (!doInflectMatch)
      {
        Trace("rpc-debug2") << "...fail (no inflection)" << std::endl;
        return false;
      }
      // The conclusion term may actually change type. Note that we must rewrite
      // the terms, since they may involve operators with abstract type that
      // evaluate to terms with concrete types.
      if (!rewriteConcrete(stgt).getType().isComparableTo(
              rewriteConcrete(target[1]).getType()))
      {
        Trace("rpc-debug2") << "...fail (types)" << std::endl;
        return false;
      }
      // the missing transitivity link is a subgoal to prove
      transEq = stgt.eqNode(target[1]);
      Trace("rpc-debug2") << "  Try transitive with " << transEq << std::endl;
    }
    // do its conditions hold?
    // Get the conditions, substituted { vars -> subs } and with side conditions
    // evaluated.
    if (!impliedVs.empty())
    {
      std::vector<Node> vsall = vars;
      std::vector<Node> subsall = subs;
      vsall.insert(vsall.end(), impliedVs.begin(), impliedVs.end());
      subsall.insert(subsall.end(), impliedSs.begin(), impliedSs.end());
      if (!rpr.getObligations(vsall, subsall, vcs))
      {
        // cannot get conditions, likely due to failed side condition
        Trace("rpc-debug2") << "...fail (obligations)" << std::endl;
        return false;
      }
    }
    else if (!rpr.getObligations(vars, subs, vcs))
    {
      // cannot get conditions, likely due to failed side condition
      Trace("rpc-debug2") << "...fail (obligations)" << std::endl;
      return false;
    }
    // Prove transitive equality last. We choose this order since the
    // transitive equality is expected to be the hardest to prove. Also, the
    // conditions may guard instances where the RHS is not well typed (e.g.
    // bv-eq-extract-elim1,2,3).
    if (!transEq.isNull())
    {
      vcs.push_back(transEq);
    }
  }
  // First, check which premises are non-trivial, and if there is a trivial
  // failure. Those that are non-trivial are added to condToProve.
  std::vector<Node> condToProve;
  for (const Node& cond : vcs)
  {
    Assert(cond.getKind() == Kind::EQUAL);
    // substitute to get the condition-to-prove
    RewriteProofStatus cid;
    // check whether condition is already known to hold or not hold
    if (proveInternalBase(cond, cid))
    {
      if (cid == RewriteProofStatus::FAIL)
      {
        // does not hold, we fail
        Trace("rpc-debug2") << "...fail (simple condition failure for " << cond
                            << ")" << std::endl;
        return false;
      }
      // already holds, continue
      continue;
    }
    if (!doRecurse || (decRecLimit && d_currRecLimit == 0))
    {
      d_currFailResource = true;
      // we can't apply recursion, return false
      Trace("rpc-debug2") << "...fail (recursion limit)" << std::endl;
      return false;
    }
    // save, to check below
    condToProve.push_back(cond);
  }
  // if we have any sub-conditions to prove, we require decrementing the
  // recursion limit
  if (!condToProve.empty())
  {
    // we could only add condToProve if d_currRecLimit>0 above.
    Assert(!decRecLimit || d_currRecLimit > 0);
    if (decRecLimit)
    {
      d_currRecLimit--;
      if (d_currStepLimit == 0)
      {
        d_currFailResource = true;
        return false;
      }
      d_currStepLimit--;
    }
    Trace("rpc-debug") << "Recurse rule "
                       << (id == RewriteProofStatus::DSL ? toString(r)
                                                         : toString(id))
                       << std::endl;
    bool recSuccess = true;
    // if no trivial failures, go back and try to recursively prove
    for (const Node& cond : condToProve)
    {
      Trace("rpc-infer-sc") << "Check condition: " << cond << std::endl;
      // recursively check if the condition holds
      RewriteProofStatus cid = proveInternal(cond);
      if (cid == RewriteProofStatus::FAIL)
      {
        // print reason for failure
        Trace("rpc-infer-debug")
            << "required: " << cond << " for " << id << std::endl;
        recSuccess = false;
        break;
      }
    }
    if (decRecLimit)
    {
      d_currRecLimit++;
    }
    if (!recSuccess)
    {
      return false;
    }
  }
  // successfully found instance of rule
  if (TraceIsOn("rpc-infer"))
  {
    Trace("rpc-infer") << "INFER " << target << " by " << id
                       << (transEq.isNull() ? "" : " + TRANS") << std::endl;
  }
  // cache the success
  ProvenInfo* pi = &d_pcache[target];
  if (!transEq.isNull())
  {
    Trace("rpc-debug2") << "..." << target << " proved by TRANS" << std::endl;
    Node transEqStart = target[0].eqNode(transEq[0]);
    // proves both
    pi->d_id = RewriteProofStatus::TRANS;
    pi->d_vars.clear();
    pi->d_vars.push_back(transEqStart);
    pi->d_vars.push_back(transEq);
    Trace("rpc-debug2") << "...original equality was " << transEqStart
                        << std::endl;
    // we also prove the original
    pi = &d_pcache[transEqStart];
  }
  pi->d_id = pic.d_id;
  pi->d_dslId = pic.d_dslId;
  if (pic.isInternalRule())
  {
    pi->d_vars = pic.d_vars;
  }
  else
  {
    pi->d_vars = vars;
    pi->d_subs = subs;
    if (!impliedVs.empty())
    {
      pi->d_vars.insert(pi->d_vars.end(), impliedVs.begin(), impliedVs.end());
      pi->d_subs.insert(pi->d_subs.end(), impliedSs.begin(), impliedSs.end());
    }
  }
  Trace("rpc-debug2") << "...target proved by " << d_pcache[target].d_id
                      << std::endl;
  // success
  return true;
}

bool RewriteDbProofCons::proveInternalBase(const Node& eqi,
                                           RewriteProofStatus& idb)
{
  Trace("rpc-debug2") << "Prove internal base: " << eqi << "?" << std::endl;
  Assert(eqi.getKind() == Kind::EQUAL);
  // if we are currently trying to prove this, fail
  if (d_currProving.find(eqi) != d_currProving.end())
  {
    Trace("rpc-debug2") << "...fail (already proving)" << std::endl;
    idb = RewriteProofStatus::FAIL;
    return true;
  }
  // already cached?
  std::unordered_map<Node, ProvenInfo>::iterator it = d_pcache.find(eqi);
  if (it != d_pcache.end())
  {
    if (it->second.d_id != RewriteProofStatus::FAIL)
    {
      // proof exists, return
      idb = it->second.d_id;
      Trace("rpc-debug2") << "...success, already exists" << std::endl;
      return true;
    }
    if (it->second.d_failMaxDepth == -1)
    {
      idb = it->second.d_id;
      Trace("rpc-debug2") << "...fail (depth independent)" << std::endl;
      return true;
    }
    if (d_currRecLimit <= it->second.d_failMaxDepth)
    {
      idb = it->second.d_id;
      Trace("rpc-debug2") << "...fail (at higher depth)" << std::endl;
      return true;
    }
    Trace("rpc-debug2") << "...unknown (already fail)" << std::endl;
    // Will not succeed below, since we know we've already tried. Hence, we
    // are in a situation where we have yet to succeed to prove eqi for some
    // depth, but we are currently trying at a higher maximum depth.
    return false;
  }
  // reflexivity, applied potentially to non-Booleans
  if (eqi[0] == eqi[1])
  {
    ProvenInfo& pi = d_pcache[eqi];
    idb = RewriteProofStatus::REFL;
    pi.d_id = idb;
    Trace("rpc-debug2") << "...success, refl" << std::endl;
    return true;
  }
  // non-well-typed equalities cannot be proven
  // also, variables cannot be rewritten
  if (eqi.getTypeOrNull().isNull()
      || (eqi[0].isVar() && !eqi[0].getTypeOrNull().isBoolean()))
  {
    Trace("rpc-debug2") << "...fail ("
                        << (eqi[0].isVar() ? "variable" : "ill-typed") << ")"
                        << std::endl;
    ProvenInfo& pi = d_pcache[eqi];
    idb = RewriteProofStatus::FAIL;
    pi.d_failMaxDepth = -1;
    pi.d_id = idb;
    return true;
  }
  // evaluate the two sides of the equality, without help of the rewriter
  Node ev[2];
  bool evalSuccess = true;
  for (size_t i = 0; i < 2; i++)
  {
    ev[i] = doEvaluate(eqi[i]);
    Trace("rpc-debug2") << "...evaluate " << eqi[i] << " to " << ev[i]
                        << std::endl;
    if (ev[i].isNull())
    {
      // does not evaluate
      // If it rewrites to false, then it is obviously infeasible. Notice that
      // rewriting is more expensive than evaluation, so we do it as a second
      // resort.
      Node lhs = i == 1 ? ev[0] : eqi[0];
      Node eq = lhs.eqNode(eqi[1]);

      if (eq.getTypeOrNull().isNull())
      {
        ProvenInfo& pi = d_pcache[eqi];
        idb = RewriteProofStatus::FAIL;
        pi.d_failMaxDepth = -1;
        pi.d_id = idb;
        Trace("rpc-debug2") << "...fail, ill-typed equality" << std::endl;
        return true;
      }
      Node eqr = rewriteConcrete(eq);
      if (eqr.isConst())
      {
        // definitely not true
        if (!eqr.getConst<bool>())
        {
          ProvenInfo& pi = d_pcache[eqi];
          Trace("rpc-debug2") << "fail, infeasible due to rewriting: " << eqi[0]
                              << " == " << eqi[1] << std::endl;
          idb = RewriteProofStatus::FAIL;
          pi.d_failMaxDepth = -1;
          pi.d_id = idb;
          return true;
        }
        // NOTE: if eqr does not rewrite to true, it still could be true, hence
        // we fail
      }
      evalSuccess = false;
      break;
    }
  }
  if (evalSuccess)
  {
    ProvenInfo& pi = d_pcache[eqi];
    // we can evaluate both sides, check to see if the values are the same
    if (ev[0] == ev[1])
    {
      Trace("rpc-debug2") << "...success, eval" << std::endl;
      idb = RewriteProofStatus::EVAL;
    }
    else
    {
      Trace("rpc-debug2") << "...fail (eval " << ev[0] << " and " << ev[1]
                          << ")" << std::endl;
      idb = RewriteProofStatus::FAIL;
      // failure relies on nothing, depth is 0
      pi.d_failMaxDepth = -1;
    }
    // cache it
    pi.d_id = idb;
    return true;
  }
  // A constant cannot be rewritten. An exception is arithmetic equalities
  // that are valid, e.g. (= 0 (- (str.len x) (str.len x))), which may arise as
  // the defining condition of a variable in a conditional rewrite rule, and
  // which can be shown e.g. by arithmetic normalization.
  if (eqi[0].isConst()
      && (!eqi[0].getType().isRealOrInt() || rewriteConcrete(eqi) != d_true))
  {
    Trace("rpc-debug2") << "...fail (constant head)" << std::endl;
    ProvenInfo& pi = d_pcache[eqi];
    idb = RewriteProofStatus::FAIL;
    pi.d_failMaxDepth = -1;
    pi.d_id = idb;
    return true;
  }
  Trace("rpc-debug2") << "...unknown (default)" << std::endl;
  // otherwise, we fail to either prove or disprove the equality
  return false;
}

bool RewriteDbProofCons::ensureProofInternal(CDProof* cdp, const Node& eqi)
{
  // Note that the equalities we traverse below (and which are the keys of
  // d_pcache) are in the representation used by the internal search, where
  // indexed operators may have been lifted to APPLY_INDEXED_SYMBOLIC. The
  // proof we construct is for their folded form, hence every conclusion and
  // premise passed to cdp below is wrapped in a call to fold. Note that fold
  // is the identity (and does no traversal at all) unless the current call
  // involves indexed operators, which is the common case.
  // note we could use single internal cdp to improve subproof sharing
  NodeManager* nm = nodeManager();
  std::unordered_map<TNode, bool> visited;
  std::unordered_map<TNode, std::vector<Node>> premises;
  std::unordered_map<TNode, std::vector<Node>> pfArgs;
  std::unordered_map<TNode, bool>::iterator it;
  bool inserted;
  std::unordered_map<Node, ProvenInfo>::iterator itd;
  std::vector<Node>::iterator itv;
  std::vector<TNode> visit;
  TNode cur;
  visit.push_back(eqi);
  do
  {
    cur = visit.back();
    visit.pop_back();
    std::tie(it, inserted) = visited.emplace(cur, false);
    itd = d_pcache.find(cur);
    Assert(itd != d_pcache.end());
    ProvenInfo& pcur = itd->second;
    Assert(cur.getKind() == Kind::EQUAL);
    if (inserted)
    {
      Trace("rpc-debug") << "Ensure proof for " << cur << std::endl;
      visit.push_back(cur);
      // may already have a proof rule from a previous call
      if (cdp->hasStep(fold(cur)))
      {
        it->second = true;
        Trace("rpc-debug") << "...already proven" << std::endl;
      }
      else
      {
        Assert(pcur.d_id != RewriteProofStatus::FAIL);
        Trace("rpc-debug") << "...proved via " << pcur.d_id << std::endl;
        if (pcur.d_id == RewriteProofStatus::REFL)
        {
          it->second = true;
          // trivial proof
          Assert(cur[0] == cur[1]);
          Node fcur = fold(cur);
          cdp->addStep(fcur, ProofRule::REFL, {}, {fcur[0]});
        }
        else if (pcur.d_id == RewriteProofStatus::EVAL)
        {
          it->second = true;
          // NOTE: this could just evaluate the equality itself
          Assert(cur.getKind() == Kind::EQUAL);
          Node fcur = fold(cur);
          std::vector<Node> transc;
          for (size_t i = 0; i < 2; ++i)
          {
            Node curv = doEvaluate(fcur[i]);
            if (curv == fcur[i])
            {
              continue;
            }
            // trivial evaluation
            if (!ensureProofEvaluate(cdp, fcur[i]))
            {
              return false;
            }
            Node eq = fcur[i].eqNode(curv);
            // flip orientation for second child
            transc.push_back(i == 1 ? curv.eqNode(fcur[i]) : eq);
          }
          if (transc.size() == 2)
          {
            // do transitivity if both sides evaluate
            cdp->addStep(fcur, ProofRule::TRANS, transc, {});
          }
        }
        else
        {
          std::vector<Node>& ps = premises[cur];
          std::vector<Node>& pfac = pfArgs[cur];
          if (pcur.isInternalRule())
          {
            // premises are the steps, stored in d_vars
            ps.insert(ps.end(), pcur.d_vars.begin(), pcur.d_vars.end());
          }
          else
          {
            Assert(cur.getKind() == Kind::EQUAL);
            Assert(pcur.d_dslId != ProofRewriteRule::NONE);
            // add the DSL proof rule we used
            pfac.push_back(
                nm->mkConstInt(Rational(static_cast<uint32_t>(pcur.d_dslId))));
            if (pcur.d_id == RewriteProofStatus::DSL)
            {
              const RewriteProofRule& rpr = d_db->getRule(pcur.d_dslId);
              // compute premises based on the used substitution
              // build the substitution context
              const std::vector<Node>& vs = rpr.getVarList();
              Assert(pcur.d_vars.size() == vs.size());
              std::vector<Node> rsubs;
              // must order the variables to match order of rewrite rule
              for (const Node& v : vs)
              {
                itv = std::find(pcur.d_vars.begin(), pcur.d_vars.end(), v);
                size_t d = std::distance(pcur.d_vars.begin(), itv);
                Assert(d < pcur.d_subs.size());
                rsubs.push_back(pcur.d_subs[d]);
              }
              // Get the conditions, store into premises of cur. Note these
              // are kept in their unfolded form, since they are the keys of
              // d_pcache; they are folded when passed to cdp below.
              if (!rpr.getObligations(vs, rsubs, ps))
              {
                DebugUnhandled() << "failed a side condition?";
                return false;
              }
              // the arguments of the proof step are the folded substitution
              std::vector<Node> frsubs = fold(rsubs);
              pfac.insert(pfac.end(), frsubs.begin(), frsubs.end());
            }
            else
            {
              Assert(pcur.d_id == RewriteProofStatus::THEORY_REWRITE);
              pfac.push_back(fold(cur));
            }
          }
          // recurse on premises
          visit.insert(visit.end(), ps.begin(), ps.end());
        }
      }
    }
    else if (!it->second)
    {
      // Now, add the proof rule. We do this after its children proofs already
      // exist.
      it->second = true;
      Assert(premises.find(cur) != premises.end());
      std::vector<Node>& ps = premises[cur];
      // get the conclusion
      Node conc;
      RewriteProofStatus status = pcur.d_id;
      if (status == RewriteProofStatus::FLATTEN)
      {
        Kind ck = cur[0].getKind();
        status = (ck == Kind::ADD || ck == Kind::NONLINEAR_MULT)
                     ? RewriteProofStatus::ARITH_POLY_NORM
                     : RewriteProofStatus::ACI_NORM;
      }
      if (status == RewriteProofStatus::TRANS)
      {
        conc = fold(ps[0][0].eqNode(ps.back()[1]));
        cdp->addStep(conc, ProofRule::TRANS, fold(ps), {});
      }
      else if (status == RewriteProofStatus::CONG)
      {
        Node fcur = fold(cur);
        std::vector<Node> fps = fold(ps);
        getCongPremises(cur[0], fcur[0], fps);
        // get the appropriate CONG rule
        std::vector<Node> cargs;
        ProofRule cr = expr::getCongRule(fcur[0], cargs);
        cdp->addStep(fcur, cr, fps, cargs);
      }
      else if (status == RewriteProofStatus::CONG_EVAL)
      {
        // congruence + evaluation, given we are trying to prove
        //   (f t1 ... tn) == c
        // This tactic checks if t1 ... tn rewrite to constants c1 ... cn.
        // If so, we try to show subgoals
        //   t1 == c1 ... tn == cn
        // The final proof is a congruence step + evaluation:
        //   (f t1 ... tn) == (f c1 ... cn) == c.
        Node fcur = fold(cur);
        Node lhs = fcur[0];
        std::vector<Node> lhsTgtc;
        if (cur[0].getMetaKind() == metakind::PARAMETERIZED)
        {
          lhsTgtc.push_back(cur[0].getOperator());
        }
        for (const Node& eq : pcur.d_vars)
        {
          Assert(eq.getKind() == Kind::EQUAL);
          lhsTgtc.push_back(eq[1]);
        }
        Node lhsTgt = fold(nm->mkNode(cur[0].getKind(), lhsTgtc));
        Node rhs = doEvaluate(fcur[1]);
        if (rhs.isNull())
        {
          Assert(false) << "Failed to evaluate " << fcur[1];
          return false;
        }
        Node eq1 = lhs.eqNode(lhsTgt);
        Node eq2 = lhsTgt.eqNode(rhs);
        std::vector<Node> transChildren = {eq1, eq2};
        std::vector<Node> fps = fold(ps);
        getCongPremises(cur[0], lhs, fps);
        // get the appropriate CONG rule
        std::vector<Node> cargs;
        ProofRule cr = expr::getCongRule(eq1[0], cargs);
        cdp->addStep(eq1, cr, fps, cargs);
        if (!ensureProofEvaluate(cdp, lhsTgt))
        {
          return false;
        }
        if (rhs != fcur[1])
        {
          if (!ensureProofEvaluate(cdp, fcur[1]))
          {
            return false;
          }
          transChildren.push_back(rhs.eqNode(fcur[1]));
        }
        cdp->addStep(fcur, ProofRule::TRANS, transChildren, {});
      }
      else if (status == RewriteProofStatus::TRUE_ELIM)
      {
        conc = fold(ps[0][0]);
        cdp->addStep(conc, ProofRule::TRUE_ELIM, fold(ps), {});
      }
      else if (status == RewriteProofStatus::TRUE_INTRO)
      {
        conc = fold(ps[0]).eqNode(d_true);
        cdp->addStep(conc, ProofRule::TRUE_INTRO, fold(ps), {});
      }
      else if (status == RewriteProofStatus::ABSORB)
      {
        Node fcur = fold(cur);
        cdp->addStep(fcur, ProofRule::ABSORB, {}, {fcur});
      }
      else if (status == RewriteProofStatus::ACI_NORM)
      {
        Node fcur = fold(cur);
        cdp->addStep(fcur, ProofRule::ACI_NORM, {}, {fcur});
      }
      else if (status == RewriteProofStatus::ARITH_POLY_NORM)
      {
        TypeNode tn =
            pcur.d_vars.empty() ? cur[0].getType() : cur[0][0].getType();
        bool isBitVec = (tn.isBitVector());
        ProofRule pr =
            isBitVec ? ProofRule::BV_POLY_NORM : ProofRule::ARITH_POLY_NORM;
        Node fcur = fold(cur);
        if (pcur.d_vars.empty())
        {
          cdp->addStep(fcur, pr, {}, {fcur});
        }
        else
        {
          ProofRule prr = isBitVec ? ProofRule::BV_POLY_NORM_EQ
                                   : ProofRule::ARITH_POLY_NORM_REL;
          Node fp = fold(pcur.d_vars[0]);
          cdp->addStep(fp, pr, {}, {fp});
          cdp->addStep(fcur, prr, {fp}, {fcur});
        }
      }
      else if (status == RewriteProofStatus::DSL_FIXED_POINT)
      {
        const RewriteProofRule& rpr = d_db->getRule(pcur.d_dslId);
        const std::vector<size_t>& path = rpr.getPathToContextVar();
        // We only want to rewrite on the relevant path. So for example
        // if our context is lambda x. (or C x), then we only apply
        // rewrites on the path that traverses the second child of
        // ors, recurisvely.
        bool emptyPath = path.empty();
        WithinPathTermContext wptc(path);
        TConvProofGenerator tcpg(d_env,
                                 nullptr,
                                 TConvPolicy::FIXPOINT,
                                 TConvCachePolicy::NEVER,
                                 "DslFixedPointTConv",
                                 emptyPath ? nullptr : &wptc);
        Trace("rpc-debug") << "Prove fixed point " << pcur.d_dslId
                           << " via:" << std::endl;
        Trace("rpc-debug") << "- path size is " << path.size() << std::endl;
        Trace("rpc-debug") << "- conclusion: " << cur << std::endl;
        size_t tc = 1;
        for (const Node& s : pcur.d_vars)
        {
          Trace("rpc-debug") << "  - step: " << s << std::endl;
          // Fixed-point steps are an explicit rewrite chain. Register them as
          // pre-rewrites so they are applied in the recorded order before
          // child rewriting changes the current redex. Note that no RARE rule
          // that is applied to fixed point mentions an indexed operator, hence
          // folding the steps does not change the path computed above.
          Node fs = fold(s);
          tcpg.addRewriteStep(fs[0],
                              fs[1],
                              cdp,
                              true,
                              TrustId::NONE,
                              false,
                              emptyPath ? 0 : tc);
          // the next rewrite should be applied at the depth that adds the
          // length of the path.
          tc += path.size();
        }
        std::shared_ptr<ProofNode> pfn = tcpg.getProofFor(fold(cur));
        Assert(pfn != nullptr);
        cdp->addProof(pfn);
      }
      else if (status == RewriteProofStatus::DSL
               || status == RewriteProofStatus::THEORY_REWRITE)
      {
        Assert(pfArgs.find(cur) != pfArgs.end());
        Assert(pcur.d_dslId != ProofRewriteRule::NONE);
        const std::vector<Node>& args = pfArgs[cur];
        ProofRule pfr;
        if (status == RewriteProofStatus::DSL)
        {
          // note the arguments are already the folded substitution
          std::vector<Node> subs(args.begin() + 1, args.end());
          const RewriteProofRule& rpr = d_db->getRule(pcur.d_dslId);
          conc = fold(rpr.getConclusionFor(subs));
          Trace("rpc-debug") << "Finalize proof for " << cur << std::endl;
          Trace("rpc-debug") << "Proved: " << fold(cur) << std::endl;
          Trace("rpc-debug") << "From: " << conc << std::endl;
          // If the conclusion still mentions an indexed operator, its
          // indices did not evaluate to numeral constants and hence could not
          // be folded. We do not construct a proof in this case, rather than
          // emit a step whose conclusion has no counterpart in external proof
          // formats. Note this is not expected to be possible, since indices
          // are always numeral constants in the terms we lift, and side
          // conditions of RARE rules compute indices that evaluate.
          if (d_currFold
              && IndexedOpFoldNodeConverter::hasIndexedSymbolic(conc))
          {
            Trace("rpc-debug")
                << "Failed to fold conclusion " << conc << std::endl;
            return false;
          }
          pfr = ProofRule::DSL_REWRITE;
          cdp->addStep(conc, pfr, fold(ps), args);
        }
        else
        {
          Assert(status == RewriteProofStatus::THEORY_REWRITE);
          Node fcur = fold(cur);
          if (fcur != cur
              && d_env.getRewriter()->rewriteViaRule(pcur.d_dslId, fcur[0])
                     != fcur[1])
          {
            // The theory rewrite no longer applies to the folded form of the
            // conclusion. This should never happen in practice; we fail here
            // instead of constructing a proof that mentions
            // APPLY_INDEXED_SYMBOLIC.
            Trace("rpc-debug") << "Failed to fold theory rewrite "
                               << pcur.d_dslId << " for " << cur << std::endl;
            return false;
          }
          // Use the utility, possibly to do macro expansion.
          // We use a fresh CDProof to avoid duplicate substeps.
          CDProof cdpt(d_env);
          d_trrc.ensureProofForTheoryRewrite(&cdpt, pcur.d_dslId, fcur);
          cdp->addProof(cdpt.getProofFor(fcur));
        }
      }
    }
  } while (!visit.empty());
  return true;
}

RewriteDbProofCons::EvalInfo RewriteDbProofCons::getEvalInfo(const Node& n)
{
  auto itv = d_evalCache.find(n);
  if (itv != d_evalCache.end())
  {
    return itv->second;
  }
  // Only possible to evaluate if we rewrite to a constant. This is worthwhile
  // to check since the rewrite of n has likely already been computed, whereas
  // the evaluator below is not (globally) cached. We can do this optimization
  // only if the term does not contain abstract subterms, which should not be
  // sent to the rewriter.
  bool hasAbstract = expr::hasAbstractSubterm(n);
  if (!hasAbstract)
  {
    Node nc = rewrite(n);
    if (!nc.isConst())
    {
      return EvalInfo();
    }
  }
  // The evaluator cannot return a sequence value. Avoid traversing the
  // entire subterm at each level of a nested sequence operation.
  Node ret;
  if (!n.getType().isSequence())
  {
    ret = d_eval.eval(n, {}, {});
  }
  Node napp;
  if (ret.isNull() && !hasAbstract)
  {
    // The evaluator does not support all operators, e.g. those on sequences,
    // nor equalities between values of all types, e.g. datatype values. We
    // evaluate the children of n, and then evaluate the operator of n applied
    // to the resulting values. This mirrors the proof constructed in
    // ensureProofEvaluate.
    napp = evaluateChildren(n);
    if (napp.isNull())
    {
      // a child does not evaluate
    }
    else if (napp != n)
    {
      ret = doEvaluate(napp);
    }
    else if (n.isConst())
    {
      ret = n;
    }
    else if (isValueEq(n))
    {
      ret = nodeManager()->mkConst(n[0] == n[1]);
    }
    else
    {
      ret =
          d_env.getRewriter()->rewriteViaRule(ProofRewriteRule::SEQ_EVAL_OP, n);
      if (!ret.isNull() && !ret.isConst())
      {
        ret = Node::null();
      }
    }
  }
  EvalInfo info{ret, napp};
  d_evalCache.emplace(n, info);
  return info;
}

Node RewriteDbProofCons::evaluateChildren(const Node& n)
{
  if (n.getNumChildren() == 0 || n.isClosure())
  {
    return n;
  }
  std::vector<Node> children;
  if (n.getMetaKind() == metakind::PARAMETERIZED)
  {
    children.push_back(n.getOperator());
  }
  bool childChanged = false;
  for (const Node& nc : n)
  {
    Node v = doEvaluate(nc);
    if (v.isNull())
    {
      return v;
    }
    childChanged = childChanged || v != nc;
    children.push_back(v);
  }
  return childChanged ? nodeManager()->mkNode(n.getKind(), children) : n;
}

bool RewriteDbProofCons::isValueEq(const Node& n)
{
  return n.getKind() == Kind::EQUAL && n[0].isConst() && n[1].isConst();
}

bool RewriteDbProofCons::ensureProofEvaluate(CDProof* cdp, const Node& n)
{
  auto [v, napp] = getEvalInfo(n);
  if (v.isNull())
  {
    Trace("rpc") << "...failed to evaluate " << n << std::endl;
    return false;
  }
  Node eq = n.eqNode(v);
  if (v == n)
  {
    cdp->addStep(eq, ProofRule::REFL, {}, {n});
    return true;
  }
  // A direct evaluation needs just one step.
  if (napp.isNull())
  {
    cdp->addStep(eq, ProofRule::EVALUATE, {}, {n});
    return true;
  }
  if (napp != n)
  {
    // n = napp by congruence, and napp = v by evaluation
    std::vector<Node> ps;
    for (size_t i = 0, nchild = n.getNumChildren(); i < nchild; ++i)
    {
      ensureProofEvaluate(cdp, n[i]);
      ps.push_back(n[i].eqNode(napp[i]));
    }
    std::vector<Node> cargs;
    ProofRule cr = expr::getCongRule(n, cargs);
    Node eqc = n.eqNode(napp);
    cdp->addStep(eqc, cr, ps, cargs);
    ensureProofEvaluate(cdp, napp);
    cdp->addStep(eq, ProofRule::TRANS, {eqc, napp.eqNode(v)}, {});
  }
  else if (isValueEq(n))
  {
    if (v.getConst<bool>())
    {
      // (= c c) = true
      Node eqc = n[0].eqNode(n[1]);
      cdp->addStep(eqc, ProofRule::REFL, {}, {n[0]});
      cdp->addStep(eq, ProofRule::TRUE_INTRO, {eqc}, {});
    }
    else
    {
      // (= c1 c2) = false for distinct values c1, c2
      Node neq = n.notNode();
      cdp->addStep(neq, ProofRule::DISTINCT_VALUES, {}, {n[0], n[1]});
      cdp->addStep(eq, ProofRule::FALSE_INTRO, {neq}, {});
    }
  }
  else
  {
    // an operator applied to sequence values
    cdp->addTheoryRewriteStep(eq, ProofRewriteRule::SEQ_EVAL_OP);
  }
  return true;
}

Node RewriteDbProofCons::getRuleConclusion(const RewriteProofRule& rpr,
                                           const std::vector<Node>& vars,
                                           const std::vector<Node>& subs,
                                           ProvenInfo& pi,
                                           bool doFixedPoint)
{
  pi.d_id = RewriteProofStatus::DSL;
  pi.d_dslId = rpr.getId();
  Node conc = rpr.getConclusion(true);
  Node concRhs = conc[1];
  Trace("rpc-ctx") << "***GET CONCLUSION " << pi.d_dslId << " for " << vars
                   << " -> " << subs << std::endl;
  // if fixed point, we continue applying
  if (doFixedPoint && rpr.isFixedPoint())
  {
    Assert(d_currFixedPointId == ProofRewriteRule::NONE);
    Assert(d_currFixedPointConc.isNull());
    d_currFixedPointId = rpr.getId();
    Node context = rpr.getContext();
    Assert(!context.isNull());
    Trace("rpc-ctx") << "Context is " << context << std::endl;
    // check if stgt also rewrites with the same rule?
    bool continueFixedPoint;
    std::vector<Node> steps;
    std::vector<std::vector<Node>> stepsSubs;
    // start from the source, match again to start the chain. Notice this is
    // required for uniformity since we want to successfully cache the first
    // step, independent of the target.
    Node ssrc = expr::narySubstitute(conc[0], vars, subs);
    Node stgt = ssrc;
    do
    {
      Trace("rpc-ctx") << "Get matches " << stgt << std::endl;
      Trace("rpc-ctx") << "Conclusion is " << concRhs << std::endl;
      continueFixedPoint = false;
      rpr.getMatches(stgt, &d_notify);
      Trace("rpc-ctx") << "...conclusion is " << d_currFixedPointConc
                       << std::endl;
      if (!d_currFixedPointConc.isNull())
      {
        // currently avoid accidental loops: arbitrarily bound to 1000
        continueFixedPoint = steps.size() <= s_fixedPointLimit;
        Assert(d_currFixedPointConc.getKind() == Kind::EQUAL);
        stepsSubs.emplace_back(d_currFixedPointSubs.begin(),
                               d_currFixedPointSubs.end());
        stgt = d_currFixedPointConc[1];
        // For example, we have now computed
        //   (str.len (str.++ x y z)) --> (+ (str.len x) (str.len (str.++ y z)))
        // where stgt is the RHS. We now want to continue to rewrite the right
        // hand side, where to find the next target term to rewrite, we match
        // the context of the rule to the RHS.
        // In particular, given a context (+ (str.len S0) ?0), we would match
        // ?0 to (str.len (str.++ y z)). This indicates that the user suggests
        // that (str.len (str.++ y z)) is the term to continue to rewrite.
        // We update stgt to this term to proceed with the loop.
        std::unordered_map<Node, Node> msubs;
        expr::match(context[1], stgt, msubs);
        Trace("rpc-ctx") << "Matching context " << context << " with " << stgt
                         << " gives " << msubs[context[0][0]] << std::endl;
        stgt = msubs[context[0][0]];
        Assert(!stgt.isNull());
        steps.push_back(stgt);
      }
      d_currFixedPointConc = Node::null();
    } while (continueFixedPoint);

    Node prev = ssrc;
    Node placeholder = context[0][0];
    Node body = context[1];
    Node currConc = body;
    std::vector<Node> rews;
    for (size_t i = 0, size = steps.size(); i < size; ++i)
    {
      const std::vector<Node>& stepSubs = stepsSubs[i];
      Node step = steps[i];
      Node source = expr::narySubstitute(conc[0], vars, stepSubs);
      Node target = expr::narySubstitute(body, vars, stepSubs);
      target = target.substitute(TNode(placeholder), TNode(step));
      Trace("rpc-ctx") << "Step " << source << " == " << target << " from "
                       << body << " " << vars << " -> " << stepSubs << ", "
                       << placeholder << " -> " << step << std::endl;
      Node req = source.eqNode(target);
      rews.push_back(req);
      // will prove this via a DSL rewrite
      ProvenInfo& dpi = d_pcache[req];
      dpi.d_id = pi.d_id;
      dpi.d_dslId = pi.d_dslId;
      dpi.d_vars = vars;
      dpi.d_subs = stepSubs;
      currConc = expr::narySubstitute(currConc, vars, stepSubs);
      Node prevConc = currConc;
      if (i < size - 1)
      {
        currConc = currConc.substitute(TNode(placeholder), TNode(body));
      }
      Node stepConc = prevConc.substitute(TNode(placeholder), TNode(step));
      prev = stepConc;
    }

    d_currFixedPointId = ProofRewriteRule::NONE;
    // add the transistivity rule here if needed
    if (rews.size() >= 2)
    {
      pi.d_id = RewriteProofStatus::DSL_FIXED_POINT;
      // store steps in d_vars
      pi.d_vars = rews;
      Trace("rpc-ctx") << "***RETURN fixed point " << rews << std::endl;
      // return the end of the chain, which will be used for constrained
      // matching
      return prev;
    }
  }

  Node ret = expr::narySubstitute(concRhs, vars, subs);
  Trace("rpc-ctx") << "***RETURN " << ret << std::endl;
  return ret;
}

Node RewriteDbProofCons::rewriteConcrete(const Node& n)
{
  if (expr::hasAbstractSubterm(n))
  {
    return n;
  }
  return rewrite(n);
}

Node RewriteDbProofCons::fold(const Node& n)
{
  if (!d_currFold)
  {
    // Common case: the current call does not involve indexed operators, so
    // folding is guaranteed to be the identity. We avoid the traversal (and
    // populating the cache of d_iofnc) entirely here.
    return n;
  }
  return d_iofnc.convert(n);
}

void RewriteDbProofCons::getCongPremises(const Node& n,
                                         const Node& fn,
                                         std::vector<Node>& ps)
{
  if (n.getKind() != Kind::APPLY_INDEXED_SYMBOLIC
      || fn.getKind() == Kind::APPLY_INDEXED_SYMBOLIC)
  {
    // not an application of an indexed operator, or it was not folded
    return;
  }
  Assert(ps.size() == n.getNumChildren());
  Assert(ps.size() > fn.getNumChildren());
  // the leading premises are the (trivial) equalities between indices
  ps.erase(ps.begin(), ps.begin() + (ps.size() - fn.getNumChildren()));
}

std::vector<Node> RewriteDbProofCons::fold(const std::vector<Node>& ns)
{
  if (!d_currFold)
  {
    return ns;
  }
  std::vector<Node> ret;
  ret.reserve(ns.size());
  for (const Node& n : ns)
  {
    ret.emplace_back(d_iofnc.convert(n));
  }
  return ret;
}

Node RewriteDbProofCons::doFlatten(const Node& n)
{
  Kind k = n.getKind();
  // must be able to prove with ACI_NORM or ARITH_POLY_NORM
  if (expr::isAssocCommIdem(k) || expr::isAssoc(k) || k == Kind::ADD
      || k == Kind::NONLINEAR_MULT)
  {
    return expr::algorithm::flatten(nodeManager(), n);
  }
  return n;
}

}  // namespace rewriter
}  // namespace cvc5::internal
