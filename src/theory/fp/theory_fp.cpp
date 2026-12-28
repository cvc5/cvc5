/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Theory of floating-point arithmetic.
 */

#include "theory/fp/theory_fp.h"

#include <set>
#include <unordered_map>
#include <vector>

#include "base/configuration.h"
#include "expr/node_builder.h"
#include "expr/skolem_manager.h"
#include "options/fp_options.h"
#include "smt/logic_exception.h"
#include "theory/fp/fp_word_blaster.h"
#include "theory/fp/theory_fp_rewriter.h"
#include "theory/fp/theory_fp_utils.h"
#include "theory/incomplete_id.h"
#include "theory/output_channel.h"
#include "theory/theory_model.h"
#include "util/floatingpoint.h"

using namespace std;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace fp {

/** Constructs a new instance of TheoryFp w.r.t. the provided contexts. */
TheoryFp::TheoryFp(Env& env, OutputChannel& out, Valuation valuation)
    : Theory(THEORY_FP, env, out, valuation),
      d_wordBlaster(new FpWordBlaster(nodeManager(), userContext())),
      d_registeredTerms(userContext()),
      d_purifiedArgs(userContext()),
      d_abstractionMap(userContext()),
      d_rewriter(nodeManager(), options().fp.fpExp),
      d_state(env, valuation),
      d_im(env, *this, d_state, "theory::fp::", true),
      d_notify(d_im),
      d_wbFactsCache(userContext()),
      d_invalidateModelCache(context(), true),
      d_true(nodeManager()->mkConst(true)),
      d_stats(statisticsRegistry(), "theory::fp::")
{
  // indicate we are using the default theory state and inference manager
  d_theoryState = &d_state;
  d_inferManager = &d_im;
}

TheoryRewriter* TheoryFp::getTheoryRewriter()
{
  if (!options().fp.fp)
  {
    return nullptr;
  }
  return &d_rewriter;
}

ProofRuleChecker* TheoryFp::getProofChecker() { return nullptr; }

bool TheoryFp::needsEqualityEngine(EeSetupInfo& esi)
{
  esi.d_notify = &d_notify;
  esi.d_name = "theory::fp::ee";
  return true;
}

void TheoryFp::finishInit()
{
  Assert(d_equalityEngine != nullptr);

  // Kinds that are to be handled in the congruence closure
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_ABS);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_NEG);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_ADD);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_MULT);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_DIV);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_FMA);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_SQRT);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_REM);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_RTI);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_MIN_TOTAL);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_MAX_TOTAL);

  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_LEQ);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_LT);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_NORMAL);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_SUBNORMAL);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_ZERO);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_INF);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_NAN);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_NEG);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_IS_POS);

  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_FP_FROM_IEEE_BV);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_FP_FROM_FP);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_FP_FROM_REAL);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_FP_FROM_SBV);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_FP_FROM_UBV);

  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_UBV_TOTAL);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_SBV_TOTAL);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_TO_REAL_TOTAL);

  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_COMPONENT_NAN);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_COMPONENT_INF);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_COMPONENT_ZERO);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_COMPONENT_SIGN);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_COMPONENT_EXPONENT);
  d_equalityEngine->addFunctionKind(Kind::FLOATINGPOINT_COMPONENT_SIGNIFICAND);
  d_equalityEngine->addFunctionKind(Kind::ROUNDINGMODE_BITBLAST);
}

TrustNode TheoryFp::ppRewrite(TNode node,
                              CVC5_UNUSED std::vector<SkolemLemma>& lems)
{
  Trace("fp-ppRewrite") << "TheoryFp::ppRewrite(): " << node << std::endl;

  // first, see if we need to expand definitions
  Node texp = d_rewriter.expandDefinition(node);
  if (!texp.isNull())
  {
    return TrustNode::mkTrustRewrite(node, texp, nullptr);
  }

  // The following kinds should have been removed by the
  // rewriter/expandDefinition
  Assert(node.getKind() != Kind::FLOATINGPOINT_SUB
         && node.getKind() != Kind::FLOATINGPOINT_MIN
         && node.getKind() != Kind::FLOATINGPOINT_MAX
         && node.getKind() != Kind::FLOATINGPOINT_EQ
         && node.getKind() != Kind::FLOATINGPOINT_GEQ
         && node.getKind() != Kind::FLOATINGPOINT_GT
         && node.getKind() != Kind::FLOATINGPOINT_TO_UBV
         && node.getKind() != Kind::FLOATINGPOINT_TO_SBV
         && node.getKind() != Kind::FLOATINGPOINT_TO_REAL)
      << "Expected floating-point kind " << node.getKind() << " to be removed";

  return TrustNode::null();
}

bool TheoryFp::refineAbstraction(TheoryModel* m, TNode abstract, TNode concrete)
{
  Trace("fp-refineAbstraction") << "TheoryFp::refineAbstraction(): " << abstract
                                << " vs. " << concrete << std::endl;
  NodeManager* nm = nodeManager();
  Kind k = concrete.getKind();
  if (k == Kind::FLOATINGPOINT_TO_REAL_TOTAL)
  {
    // Get the values
    Assert(m->hasTerm(abstract));
    Assert(m->hasTerm(concrete[0]));
    // Note: while the value for concrete[1] that we get from the model has to
    // be const, it is not necessarily the case that `m->hasTerm(concrete[1])`.
    // The arithmetic solver computes values for the variables in shared terms
    // but does not necessarily add the shared terms themselves.

    Node abstractValue = m->getValue(abstract);
    Node floatValue = m->getValue(concrete[0]);
    Node undefValue = m->getValue(concrete[1]);

    if (abstractValue.isNull() || floatValue.isNull() || undefValue.isNull()
        || !abstractValue.isConst() || !floatValue.isConst()
        || !undefValue.isConst())
    {
      // Without usable model values for the abstraction and its arguments we
      // cannot refine. This can happen when model construction involving
      // other theories fails to produce constants (see issue #12759). Give
      // up on this model rather than refine with corrupted values.
      ++d_stats.d_abstractionUnusableValues;
      d_im.setModelUnsound(IncompleteId::FP_ABSTRACTION_REFINEMENT);
      return false;
    }

    // Work out the actual value for those args
    Node evaluate =
        nm->mkNode(Kind::FLOATINGPOINT_TO_REAL_TOTAL, floatValue, undefValue);
    Node concreteValue = rewrite(evaluate);
    Assert(concreteValue.isConst());

    Trace("fp-refineAbstraction")
        << "TheoryFp::refineAbstraction(): " << concrete[0] << " = "
        << floatValue << std::endl
        << "TheoryFp::refineAbstraction(): " << concrete[1] << " = "
        << undefValue << std::endl
        << "TheoryFp::refineAbstraction(): " << abstract << " = "
        << abstractValue << std::endl
        << "TheoryFp::refineAbstraction(): " << concrete << " = "
        << concreteValue << std::endl;

    if (abstractValue != concreteValue)
    {
      // Refinement lemmas are only sound in the normal and subnormal case;
      // the registration lemmas (see registerTerm) fix the value of the
      // abstraction for NaN, infinity and zero arguments. Reaching this
      // point with such an argument value means the model is inconsistent
      // with the registration lemmas, e.g. because argument values were
      // corrupted by other reasoning (see issues #12340, #12759). The
      // registration lemmas were already sent in this user context, so
      // nothing new can be learned by re-sending them. Give up on this
      // model rather than crash or refine with corrupted values.
      const FloatingPoint& fv = floatValue.getConst<FloatingPoint>();
      if (!fv.isNormal() && !fv.isSubnormal())
      {
        Assert(getValuation().isModelUnsound())
            << "model value " << floatValue << " of " << concrete[0]
            << " contradicts the registration lemmas of " << abstract;
        ++d_stats.d_abstractionInconsistentValues;
        d_im.setModelUnsound(IncompleteId::FP_ABSTRACTION_REFINEMENT);
        return false;
      }

      Node defined = nm->mkNode(
          Kind::AND,
          {nm->mkNode(Kind::NOT,
                      nm->mkNode(Kind::FLOATINGPOINT_IS_NAN, concrete[0])),
           nm->mkNode(Kind::NOT,
                      nm->mkNode(Kind::FLOATINGPOINT_IS_INF, concrete[0]))});

      // Unlike rounding (see the TO_FP_FROM_REAL case below, where the
      // model-anchored equivalences had to be weakened to implications),
      // fp.to_real is exact: on defined (non-NaN, non-infinity) arguments it
      // is an order embedding, injective up to the zero class (-0 and +0 both
      // map to 0, and fp.geq/fp.leq treat them as equal). Both directions of
      // the equivalences below are therefore sound. The "backward"
      // constraints compare against the floats obtained by rounding the
      // abstraction's model value up resp. down, i.e., against the exact
      // representable bounds enclosing it.

      // First the "forward" constraints
      Node fg = nm->mkNode(
          Kind::IMPLIES,
          defined,
          nm->mkNode(
              Kind::EQUAL,
              {nm->mkNode(Kind::FLOATINGPOINT_GEQ, concrete[0], floatValue),
               nm->mkNode(Kind::GEQ, abstract, concreteValue)}));
      bool sent = handleLemma(fg, InferenceId::FP_PREPROCESS);

      Node fl = nm->mkNode(
          Kind::IMPLIES,
          defined,
          nm->mkNode(
              Kind::EQUAL,
              {nm->mkNode(Kind::FLOATINGPOINT_LEQ, concrete[0], floatValue),
               nm->mkNode(Kind::LEQ, abstract, concreteValue)}));
      sent = handleLemma(fl, InferenceId::FP_PREPROCESS) || sent;

      // Then the backwards constraints
      Node floatAboveAbstract = rewrite(
          nm->mkNode(Kind::FLOATINGPOINT_TO_FP_FROM_REAL,
                     {nm->mkConst(FloatingPointToFPReal(
                          concrete[0].getType().getConst<FloatingPointSize>())),
                      nm->mkConst(RoundingMode::ROUND_TOWARD_POSITIVE),
                      abstractValue}));

      Node bg = nm->mkNode(
          Kind::IMPLIES,
          defined,
          nm->mkNode(
              Kind::EQUAL,
              {nm->mkNode(
                   Kind::FLOATINGPOINT_GEQ, concrete[0], floatAboveAbstract),
               nm->mkNode(Kind::GEQ, abstract, abstractValue)}));
      sent = handleLemma(bg, InferenceId::FP_PREPROCESS) || sent;

      Node floatBelowAbstract = rewrite(
          nm->mkNode(Kind::FLOATINGPOINT_TO_FP_FROM_REAL,
                     {nm->mkConst(FloatingPointToFPReal(
                          concrete[0].getType().getConst<FloatingPointSize>())),
                      nm->mkConst(RoundingMode::ROUND_TOWARD_NEGATIVE),
                      abstractValue}));

      Node bl = nm->mkNode(
          Kind::IMPLIES,
          defined,
          nm->mkNode(
              Kind::EQUAL,
              {nm->mkNode(
                   Kind::FLOATINGPOINT_LEQ, concrete[0], floatBelowAbstract),
               nm->mkNode(Kind::LEQ, abstract, abstractValue)}));
      sent = handleLemma(bl, InferenceId::FP_PREPROCESS) || sent;
      // TODO : see if the overflow conditions could be improved #1914

      if (!sent)
      {
        // All refinement lemmas for these model values were already sent in a
        // previous round, yet the model still violates them: the model is
        // inconsistent with the current assertions (cf. the non-normal case
        // above). Note that fg and fl above are equivalences and that their
        // left-hand sides hold in the model (concrete[0] is floatValue), thus
        // together they force abstract to be concreteValue and do exclude
        // this model. Give up on it rather than accept it.
        Assert(getValuation().isModelUnsound())
            << "model of " << abstract << " violates its refinement lemmas";
        ++d_stats.d_abstractionNoProgress;
        d_im.setModelUnsound(IncompleteId::FP_ABSTRACTION_REFINEMENT);
      }
      return sent;
    }
    else
    {
      // No refinement needed
      return false;
    }
  }
  else if (k == Kind::FLOATINGPOINT_TO_FP_FROM_REAL)
  {
    // Get the values
    Assert(m->hasTerm(abstract)) << "Term " << abstract << " not in model";
    Assert(m->hasTerm(concrete[0]))
        << "Term " << concrete[0] << " not in model";
    // Note: while the value for concrete[1] that we get from the model has to
    // be const, it is not necessarily the case that `m->hasTerm(concrete[1])`.
    // The arithmetic solver computes values for the variables in shared terms
    // but does not necessarily add the shared terms themselves.

    Node abstractValue = m->getValue(abstract);
    Node rmValue = m->getValue(concrete[0]);
    Node realValue = m->getValue(concrete[1]);

    if (abstractValue.isNull() || rmValue.isNull() || realValue.isNull()
        || !abstractValue.isConst() || !rmValue.isConst()
        || !realValue.isConst())
    {
      // See the FLOATINGPOINT_TO_REAL_TOTAL case above.
      ++d_stats.d_abstractionUnusableValues;
      d_im.setModelUnsound(IncompleteId::FP_ABSTRACTION_REFINEMENT);
      return false;
    }

    // Work out the actual value for those args
    Node evaluate =
        nm->mkNode(Kind::FLOATINGPOINT_TO_FP_FROM_REAL,
                   nm->mkConst(FloatingPointToFPReal(
                       concrete.getType().getConst<FloatingPointSize>())),
                   rmValue,
                   realValue);
    Node concreteValue = rewrite(evaluate);
    Assert(concreteValue.isConst());

    Trace("fp-refineAbstraction")
        << "TheoryFp::refineAbstraction(): " << concrete[0] << " = " << rmValue
        << std::endl
        << "TheoryFp::refineAbstraction(): " << concrete[1] << " = "
        << realValue << std::endl
        << "TheoryFp::refineAbstraction(): " << abstract << " = "
        << abstractValue << std::endl
        << "TheoryFp::refineAbstraction(): " << concrete << " = "
        << concreteValue << std::endl;

    if (abstractValue != concreteValue)
    {
      // A conversion from real never yields NaN (ensured by the rewriter for
      // concreteValue) and registerTerm rules out NaN for the abstraction
      // skolem. Reaching this point with a NaN value means the model is
      // inconsistent with the registration lemmas (see issue #12354). The
      // registration lemmas were already sent in this user context, so
      // nothing new can be learned by re-sending them. Give up on this
      // model rather than crash.
      if (abstractValue.getConst<FloatingPoint>().isNaN()
          || concreteValue.getConst<FloatingPoint>().isNaN())
      {
        Assert(getValuation().isModelUnsound())
            << "NaN model value of " << abstract
            << " contradicts its registration lemmas";
        ++d_stats.d_abstractionInconsistentValues;
        d_im.setModelUnsound(IncompleteId::FP_ABSTRACTION_REFINEMENT);
        return false;
      }

      Node correctRoundingMode = nm->mkNode(Kind::EQUAL, concrete[0], rmValue);
      // TODO : Generalise to all rounding modes  #1914

      RoundingMode rm = rmValue.getConst<RoundingMode>();
      bool sent = false;

      // For a float constant c and a fixed rounding mode, to_fp(rm, x) >=_fp c
      // holds iff x is (strictly) above the exact real lower boundary of c's
      // rounding cell, and dually to_fp(rm, x) <=_fp c holds iff x is
      // (strictly) below the lower boundary of the cell of nextUp(c). These
      // cell-boundary equivalences are sound and exclude the whole spurious
      // rounding cell in one step, which is required for the refinement loop
      // to converge (the model value of x could otherwise slide from cell to
      // cell indefinitely).
      //
      // Where the boundary is not available, i.e., if c is an infinity or if
      // the cell of c is unbounded (c is the largest resp. smallest finite
      // value of its format), fall back to the monotonicity implication
      // anchored at a real v that converts to c:
      //   x >= v  -->  to_fp(rm, x) >=_fp c
      // and dually for <=. Note that only this direction is valid: rounding
      // is monotone but not injective, thus to_fp(rm, x) >=_fp to_fp(rm, v)
      // does not imply x >= v (x slightly below v may round to the same
      // float). Asserting the equivalence excludes satisfiable regions around
      // v and makes the solver refutation unsound (see issues #12370,
      // #12780). Since v is in the cell of c, this implication is the weaker,
      // model-anchored variant of the cell-boundary equivalence above.
      //
      // Note that the equivalences also imply the monotonicity implications
      // for every real in the cell of c, thus no additional lemmas anchored
      // at the model values are required.
      //
      // @param c The float to anchor the lemmas at, must not be NaN.
      // @param v A real that converts to c, null if there is none.
      auto sendCellLemmas = [&](const FloatingPoint& c, TNode v) {
        Assert(!c.isNaN());
        Node cn = nm->mkConst(c);
        Node geq = nm->mkNode(Kind::FLOATINGPOINT_GEQ, abstract, cn);
        Node leq = nm->mkNode(Kind::FLOATINGPOINT_LEQ, abstract, cn);
        Node lower, upper;
        // The cell of c has a finite lower boundary unless c is an infinity or
        // the smallest finite value of its format.
        if (!c.isInfinite() && !FloatingPoint::nextDown(c).isInfinite())
        {
          auto [lb, lstrict] = utils::roundingCellLowerBound(c, rm);
          lower = nm->mkNode(Kind::EQUAL,
                             {geq,
                              nm->mkNode(lstrict ? Kind::GT : Kind::GEQ,
                                         concrete[1],
                                         nm->mkConstReal(lb))});
        }
        else if (!v.isNull())
        {
          lower = nm->mkNode(Kind::IMPLIES,
                             {nm->mkNode(Kind::GEQ, concrete[1], v), geq});
        }
        // The cell of c has a finite upper boundary, the lower boundary of the
        // cell of nextUp(c), unless c is an infinity or the largest finite
        // value of its format. Note that F <=_fp c iff not (F >=_fp nextUp(c))
        // for non-NaN F.
        FloatingPoint s = FloatingPoint::nextUp(c);
        if (!c.isInfinite() && !s.isInfinite())
        {
          // nextDown(s) is c (up to the sign of zero) and thus finite, hence
          // s being finite is all the preconditions require here
          auto [ub, sstrict] = utils::roundingCellLowerBound(s, rm);
          upper = nm->mkNode(Kind::EQUAL,
                             {leq,
                              nm->mkNode(sstrict ? Kind::LEQ : Kind::LT,
                                         concrete[1],
                                         nm->mkConstReal(ub))});
        }
        else if (!v.isNull())
        {
          upper = nm->mkNode(Kind::IMPLIES,
                             {nm->mkNode(Kind::LEQ, concrete[1], v), leq});
        }
        for (const Node& l : {lower, upper})
        {
          if (!l.isNull())
          {
            sent =
                handleLemma(nm->mkNode(Kind::IMPLIES, correctRoundingMode, l),
                            InferenceId::FP_PREPROCESS)
                || sent;
          }
        }
      };

      // Anchor the lemmas at the correct rounding of the model value of x,
      // which the model value of the abstraction disagrees with, ...
      sendCellLemmas(concreteValue.getConst<FloatingPoint>(), realValue);
      // ... and at the model value of the abstraction, which converts to
      // itself unless it is an infinity.
      const FloatingPoint& av = abstractValue.getConst<FloatingPoint>();
      Node realValueOfAbstract;
      if (!av.isInfinite())
      {
        realValueOfAbstract =
            rewrite(nm->mkNode(Kind::FLOATINGPOINT_TO_REAL_TOTAL,
                               abstractValue,
                               nm->mkConstReal(Rational(0U))));
      }
      sendCellLemmas(av, realValueOfAbstract);

      if (!sent)
      {
        // All refinement lemmas for these model values were already sent in a
        // previous round. Either the model is inconsistent with the current
        // assertions (cf. the NaN case above), or the lemmas are too weak to
        // exclude it: unlike in the FLOATINGPOINT_TO_REAL_TOTAL case above,
        // they are implications rather than equivalences, and they are
        // formulated in terms of fp.leq/fp.geq and of the rationals the
        // results denote, all of which identify -zero and +zero (which is why
        // registerTerm() constrains the sign of the abstraction separately).
        // Give up on this model rather than accept it.
        Assert(getValuation().isModelUnsound())
            << "model of " << abstract
            << " is not excluded by its refinement lemmas";
        ++d_stats.d_abstractionNoProgress;
        d_im.setModelUnsound(IncompleteId::FP_ABSTRACTION_REFINEMENT);
      }
      return sent;
    }
    else
    {
      // No refinement needed
      return false;
    }
  }
  else
  {
    Unreachable() << "Unknown abstraction";
  }

  return false;
}

void TheoryFp::wordBlastAndEquateTerm(TNode node)
{
  Trace("fp-wordBlastTerm")
      << "TheoryFp::wordBlastTerm(): " << node << std::endl;

  size_t oldSize = d_wordBlaster->d_additionalAssertions.size();

  Node wordBlasted(d_wordBlaster->wordBlast(node));

  size_t newSize = d_wordBlaster->d_additionalAssertions.size();

  if (TraceIsOn("fp-wordBlastTerm") && wordBlasted != node)
  {
    Trace("fp-wordBlastTerm")
        << "TheoryFp::wordBlastTerm(): before " << node << std::endl;
    Trace("fp-wordBlastTerm")
        << "TheoryFp::wordBlastTerm(): after  " << wordBlasted << std::endl;
  }

  Assert(oldSize <= newSize);

  NodeManager* nm = nodeManager();
  while (oldSize < newSize)
  {
    Node addA = d_wordBlaster->d_additionalAssertions[oldSize];
    Trace("fp-wordBlastTerm")
        << "TheoryFp::wordBlastTerm(): additional assertion  " << addA
        << std::endl;
    handleLemma(
        nm->mkNode(
            Kind::EQUAL, addA, nm->mkConst(cvc5::internal::BitVector(1U, 1U))),
        InferenceId::FP_EQUATE_TERM);
    ++oldSize;
  }

  // Equate the floating-point atom and the wordBlasted one.
  // Adds the bit-vectors to the bit-vector solver via sending the equality
  // as lemma to the inference manager.
  if (node.getType().isBoolean())
  {
    if (wordBlasted != node)
    {
      Assert(wordBlasted.getType().isBitVector());
      handleLemma(
          nm->mkNode(
              Kind::EQUAL,
              node,
              nm->mkNode(Kind::EQUAL,
                         wordBlasted,
                         nm->mkConst(cvc5::internal::BitVector(1U, 1U)))),
          InferenceId::FP_EQUATE_TERM);
    }
    else
    {
      Assert((node.getKind() == Kind::EQUAL));
    }
  }
  else if (node.getType().isBitVector())
  {
    if (wordBlasted != node)
    {
      Assert(wordBlasted.getType().isBitVector());
      handleLemma(nm->mkNode(Kind::EQUAL, node, wordBlasted),
                  InferenceId::FP_EQUATE_TERM);
    }
  }

  return;
}

void TheoryFp::registerTerm(TNode node)
{
  Trace("fp-registerTerm") << "TheoryFp::registerTerm(): " << node << std::endl;

  Kind k = node.getKind();
  Assert(k != Kind::FLOATINGPOINT_SUB && k != Kind::FLOATINGPOINT_EQ
         && k != Kind::FLOATINGPOINT_GEQ && k != Kind::FLOATINGPOINT_GT);

  // Add to the equality engine, always. This is required to ensure
  // getEqualityStatus works as expected when theory combination is enabled.
  if (k == Kind::EQUAL)
  {
    d_state.addEqualityEngineTriggerPredicate(node);
  }
  else
  {
    d_equalityEngine->addTerm(node);
  }

  // if not registered in this user context
  if (isRegistered(node))
  {
    return;
  }

  CVC5_UNUSED bool success = d_registeredTerms.insert(node);
  Assert(success);

  // Give the expansion of classifications in terms of equalities
  // This should make equality reasoning slightly more powerful.
  NodeManager* nm = nodeManager();
  if ((k == Kind::FLOATINGPOINT_IS_NAN) || (k == Kind::FLOATINGPOINT_IS_ZERO)
      || (k == Kind::FLOATINGPOINT_IS_INF))
  {
    FloatingPointSize s = node[0].getType().getConst<FloatingPointSize>();
    Node equalityAlias = Node::null();

    if (k == Kind::FLOATINGPOINT_IS_NAN)
    {
      equalityAlias = nm->mkNode(
          Kind::EQUAL, node[0], nm->mkConst(FloatingPoint::makeNaN(s)));
    }
    else if (k == Kind::FLOATINGPOINT_IS_ZERO)
    {
      equalityAlias = nm->mkNode(
          Kind::OR,
          {nm->mkNode(Kind::EQUAL,
                      node[0],
                      nm->mkConst(FloatingPoint::makeZero(s, true))),
           nm->mkNode(Kind::EQUAL,
                      node[0],
                      nm->mkConst(FloatingPoint::makeZero(s, false)))});
    }
    else if (k == Kind::FLOATINGPOINT_IS_INF)
    {
      equalityAlias = nm->mkNode(
          Kind::OR,
          {nm->mkNode(Kind::EQUAL,
                      node[0],
                      nm->mkConst(FloatingPoint::makeInf(s, true))),
           nm->mkNode(Kind::EQUAL,
                      node[0],
                      nm->mkConst(FloatingPoint::makeInf(s, false)))});
    }
    else
    {
      Unreachable() << "Only isNaN, isInf and isZero have aliases";
    }

    handleLemma(nm->mkNode(Kind::EQUAL, node, equalityAlias),
                InferenceId::FP_REGISTER_TERM);
  }
  else if (k == Kind::FLOATINGPOINT_TO_REAL_TOTAL)
  {
    // Purify (fp.to_real x)
    Node sk = nm->getSkolemManager()->mkPurifySkolem(node);
    Assert(sk.getKind() == Kind::SKOLEM);
    // Purify the arguments of this node and use them for the lemmas/refining
    // the abstraction. This is required to properly process nested
    // conversions and, more generally, arguments whose bottom-up model
    // evaluation may disagree with the model's leaf assignments (e.g. terms
    // containing unrefined conversions). The refinement lemmas then only
    // reference leaf skolems whose model values are direct assignments.
    Node pn = nm->mkNode(Kind::FLOATINGPOINT_TO_REAL_TOTAL,
                         {purifyArgument(node[0]), purifyArgument(node[1])});
    handleLemma(node.eqNode(sk), InferenceId::FP_REGISTER_TERM);
    d_abstractionMap.insert(sk, pn);

    // Constrain the abstraction skolem sk directly (rather than node or pn)
    // so that the model value of the abstraction cannot violate these
    // lemmas via a broken congruence chain.
    Node pd =
        nm->mkNode(Kind::IMPLIES,
                   {nm->mkNode(Kind::OR,
                               {nm->mkNode(Kind::FLOATINGPOINT_IS_NAN, pn[0]),
                                nm->mkNode(Kind::FLOATINGPOINT_IS_INF, pn[0])}),
                    nm->mkNode(Kind::EQUAL, sk, pn[1])});
    handleLemma(pd, InferenceId::FP_REGISTER_TERM);

    Node z = nm->mkNode(
        Kind::IMPLIES,
        {nm->mkNode(Kind::FLOATINGPOINT_IS_ZERO, pn[0]),
         nm->mkNode(Kind::EQUAL, sk, nm->mkConstReal(Rational(0U)))});
    handleLemma(z, InferenceId::FP_REGISTER_TERM);
    return;

    // TODO : bounds on the output from largest floats, #1914
  }
  else if (k == Kind::FLOATINGPOINT_TO_FP_FROM_REAL)
  {
    // Purify ((_ to_fp eb sb) rm x)
    Node sk = nm->getSkolemManager()->mkPurifySkolem(node);
    Assert(sk.getKind() == Kind::SKOLEM);
    // Purify the arguments of this node and use them for the lemmas/refining
    // the abstraction (see FLOATINGPOINT_TO_REAL_TOTAL above).
    Node pn = nm->mkNode(
        Kind::FLOATINGPOINT_TO_FP_FROM_REAL,
        {node.getOperator(), purifyArgument(node[0]), purifyArgument(node[1])});
    handleLemma(node.eqNode(sk), InferenceId::FP_REGISTER_TERM);
    d_abstractionMap.insert(sk, pn);

    // Constrain the abstraction skolem sk directly (see above).
    Node nnan =
        nm->mkNode(Kind::NOT, nm->mkNode(Kind::FLOATINGPOINT_IS_NAN, sk));
    handleLemma(nnan, InferenceId::FP_REGISTER_TERM);

    Node zero = nm->mkConstReal(Rational(0U));
    Node z = nm->mkNode(
        Kind::IMPLIES,
        {nm->mkNode(Kind::EQUAL, pn[1], zero),
         nm->mkNode(Kind::EQUAL,
                    sk,
                    nm->mkConst(FloatingPoint::makeZero(
                        sk.getType().getConst<FloatingPointSize>(), false)))});
    handleLemma(z, InferenceId::FP_REGISTER_TERM);

    // The sign of the result is the sign of the argument, in every rounding
    // mode and also when the conversion underflows to zero. Constraining the
    // sign here is required: the refinement lemmas in refineAbstraction are
    // formulated in terms of fp.leq/fp.geq and of the rationals the results
    // denote, all of which identify -zero and +zero, and can therefore not
    // rule out a model that assigns the abstraction a zero whose sign
    // differs from the sign of the correct rounding.
    Node sp = nm->mkNode(
        Kind::IMPLIES,
        {nm->mkNode(Kind::GT, pn[1], zero),
         nm->mkNode(Kind::NOT, nm->mkNode(Kind::FLOATINGPOINT_IS_NEG, sk))});
    handleLemma(sp, InferenceId::FP_REGISTER_TERM);

    Node sn = nm->mkNode(
        Kind::IMPLIES,
        {nm->mkNode(Kind::LT, pn[1], zero),
         nm->mkNode(Kind::NOT, nm->mkNode(Kind::FLOATINGPOINT_IS_POS, sk))});
    handleLemma(sn, InferenceId::FP_REGISTER_TERM);
    return;

    // TODO : rounding-mode specific bounds on floats that don't give infinity
    // BEWARE of directed rounding!   #1914
  }

  /* When not word-blasting lazier, we word-blast every term on
   * registration. */
  if (!options().fp.fpLazyWb)
  {
    wordBlastAndEquateTerm(node);
  }
}

bool TheoryFp::isRegistered(TNode node)
{
  return d_registeredTerms.find(node) != d_registeredTerms.end();
}

void TheoryFp::preRegisterTerm(TNode node)
{
  if (!options().fp.fp)
  {
    std::stringstream ss;
    ss << "Floating points not available in this configuration, try "
          "--fp.";
    throw SafeLogicException(ss.str());
  }
  if (!options().fp.fpExp)
  {
    // check whether it is using an experimental type. This should be
    // (almost) fully subsumed by the check in the rewriter, but is required
    // e.g. for terms with 0 children which are not rewritten.
    utils::checkForExperimentalFloatingPointType(node);
  }
  Trace("fp-preRegisterTerm")
      << "TheoryFp::preRegisterTerm(): " << node << std::endl;
  registerTerm(node);
  return;
}

bool TheoryFp::handleLemma(Node node, InferenceId id)
{
  Trace("fp") << "TheoryFp::handleLemma(): asserting " << node << std::endl;
  Node lemma = rewrite(node);
  if (lemma != d_true)
  {
    /* We only send non-trivial lemmas. */
    return d_im.lemma(lemma, id);
  }
  return false;
}

bool TheoryFp::propagateLit(TNode node)
{
  Trace("fp") << "TheoryFp::propagateLit(): propagate " << node << std::endl;
  return d_im.propagateLit(node);
}

void TheoryFp::conflictEqConstantMerge(TNode t1, TNode t2)
{
  Trace("fp") << "TheoryFp::conflictEqConstantMerge(): conflict detected"
              << std::endl;
  d_im.conflictEqConstantMerge(t1, t2);
}

bool TheoryFp::needsCheckLastEffort()
{
  // only need to check if we have added to the abstraction map, otherwise
  // postCheck below is a no-op.
  return !d_abstractionMap.empty();
}

void TheoryFp::postCheck(Effort level)
{
  d_invalidateModelCache = true;

  /* Resolve the abstractions for the conversion lemmas */
  if (level == EFFORT_LAST_CALL)
  {
    Trace("fp-abstraction")
        << "TheoryFp::check(): checking abstractions" << std::endl;
    TheoryModel* m = getValuation().getModel();
    for (const auto& [abstract, concrete] : d_abstractionMap)
    {
      Trace("fp-abstraction")
          << "TheoryFp::check(): Abstraction: " << abstract << std::endl;
      if (m->hasTerm(abstract))
      {  // Is actually used in the model
        Trace("fp-abstraction")
            << "TheoryFp::check(): ... relevant" << std::endl;
        refineAbstraction(m, abstract, concrete);
      }
      else
      {
        Trace("fp-abstraction")
            << "TheoryFp::check(): ... not relevant" << std::endl;
      }
    }
  }

  Trace("fp") << "TheoryFp::check(): completed" << std::endl;
  /* Checking should be handled by the bit-vector engine */
}

bool TheoryFp::preNotifyFact(TNode atom,
                             CVC5_UNUSED bool pol,
                             CVC5_UNUSED TNode fact,
                             CVC5_UNUSED bool isPrereg,
                             CVC5_UNUSED bool isInternal)
{
  /* Word-blast lazier if configured. */
  if (options().fp.fpLazyWb
      && d_wbFactsCache.find(atom) == d_wbFactsCache.end())
  {
    d_wbFactsCache.insert(atom);
    wordBlastAndEquateTerm(atom);
  }

  if (atom.getKind() == Kind::EQUAL)
  {
    Assert(!(atom[0].getType().isFloatingPoint()
             || atom[0].getType().isRoundingMode())
           || isRegistered(atom[0]));
    Assert(!(atom[1].getType().isFloatingPoint()
             || atom[1].getType().isRoundingMode())
           || isRegistered(atom[1]));
    registerTerm(atom);  // Needed for float equalities
  }
  else
  {
    // A system-wide invariant; predicates are registered before they are
    // asserted
    Assert(isRegistered(atom));

    if (!d_equalityEngine->isFunctionKind(atom.getKind()))
    {
      return true;
    }
  }
  return false;
}

void TheoryFp::notifySharedTerm(TNode n)
{
  /* Word-blast lazier if configured. */
  if (options().fp.fpLazyWb && d_wbFactsCache.find(n) == d_wbFactsCache.end())
  {
    d_wbFactsCache.insert(n);
    wordBlastAndEquateTerm(n);
  }
}

Node TheoryFp::getCandidateModelValue(TNode node)
{
  if (d_invalidateModelCache.get())
  {
    d_modelCache.clear();
  }
  d_invalidateModelCache.set(false);

  std::vector<TNode> visit;
  std::unordered_map<TNode, bool> visited;

  TNode cur;
  visit.push_back(node);
  do
  {
    cur = visit.back();
    visit.pop_back();

    auto it = d_modelCache.find(cur);
    if (it != d_modelCache.end() && !it->second.isNull())
    {
      continue;
    }

    auto vit = visited.find(cur);
    if (vit != visited.end() && vit->second)
    {
      continue;
    }

    if (cur.isConst())
    {
      d_modelCache[cur] = cur;
      visited[cur] = true;
      continue;
    }

    Node value;

    Kind kind = cur.getKind();
    if (kind == Kind::FLOATINGPOINT_TO_FP_FROM_SBV
        || kind == Kind::FLOATINGPOINT_TO_FP_FROM_UBV
        || kind == Kind::FLOATINGPOINT_TO_FP_FROM_REAL
        || kind == Kind::FLOATINGPOINT_TO_FP_FROM_IEEE_BV
        || Theory::isLeafOf(cur, theory::THEORY_FP))
    {
      if (cur.getType().isFloatingPoint() || cur.getType().isRoundingMode())
      {
        value = d_wordBlaster->getValue(cur);
      }
      else
      {
        value = d_valuation.getCandidateModelValue(cur);
        if (value.isNull())
        {
          return value;
        }
      }
      d_modelCache[cur] = value;
      visited[cur] = true;
      continue;
    }

    if (vit == visited.end())
    {
      visit.push_back(cur);
      visited.emplace(cur, false);
      visit.insert(visit.end(), cur.begin(), cur.end());
    }
    else if (!vit->second)
    {
      NodeBuilder nb(nodeManager(), kind);
      if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
      {
        nb << cur.getOperator();
      }

      std::unordered_map<Node, Node>::iterator iit;
      for (const TNode& child : cur)
      {
        iit = d_modelCache.find(child);
        Assert(iit != d_modelCache.end());
        Assert(!iit->second.isNull());
        nb << iit->second;
      }
      d_modelCache[cur] = rewrite(nb.constructNode());
      vit->second = true;
    }
  } while (!visit.empty());

  auto it = d_modelCache.find(node);
  Assert(it != d_modelCache.end());
  // The value may be non-constant, since the word-blaster gives us terms over
  // the bit-vector variables introduced by word-blasting, which are not
  // evaluated here. Such terms are not model values: two of them may be
  // syntactically different but equal in the model. Hence, we report that no
  // value is available, as callers may otherwise assume that distinct values
  // are disequal (e.g. when computing care pairs for array indices).
  if (it->second.isNull() || !it->second.isConst())
  {
    return Node::null();
  }
  return it->second;
}

TrustNode TheoryFp::explain(TNode n)
{
  Trace("fp") << "TheoryFp::explain(): explain " << n << std::endl;

  // All things we assert directly (and not via bit-vector) should
  // come from the equality engine so this should be sufficient...
  std::vector<TNode> assumptions;

  bool polarity = n.getKind() != Kind::NOT;
  TNode atom = polarity ? n : n[0];
  if (atom.getKind() == Kind::EQUAL)
  {
    d_equalityEngine->explainEquality(atom[0], atom[1], polarity, assumptions);
  }
  else
  {
    d_equalityEngine->explainPredicate(atom, polarity, assumptions);
  }

  // build conjunct
  NodeManager* nm = nodeManager();
  Node exp = nm->mkAnd(assumptions);
  return TrustNode::mkTrustPropExp(n, exp, nullptr);
}

EqualityStatus TheoryFp::getEqualityStatus(TNode a, TNode b)
{
  Node value_a = getCandidateModelValue(a);
  Node value_b = getCandidateModelValue(b);
  if (value_a.isNull() || value_b.isNull())
  {
    return EqualityStatus::EQUALITY_UNKNOWN;
  }
  if (value_a == value_b)
  {
    Trace("theory-fp") << EqualityStatus::EQUALITY_TRUE_IN_MODEL << std::endl;
    return EqualityStatus::EQUALITY_TRUE_IN_MODEL;
  }
  // Candidate model values are constants, hence distinct values are disequal.
  Assert(value_a.isConst() && value_b.isConst());
  Trace("theory-fp") << EqualityStatus::EQUALITY_FALSE_IN_MODEL << std::endl;
  return EqualityStatus::EQUALITY_FALSE_IN_MODEL;
}

bool TheoryFp::collectModelInfo(TheoryModel* m,
                                const std::set<Node>& relevantTerms)
{
  // this override behavior to not assert equality engine
  return collectModelValues(m, relevantTerms);
}

bool TheoryFp::collectModelValues(TheoryModel* m, const std::set<Node>& termSet)
{
  Trace("fp-collectModelValues")
      << "TheoryFp::collectModelValues(): begin" << std::endl;
  if (TraceIsOn("fp-collectModelValues"))
  {
    for (std::set<Node>::const_iterator i(termSet.begin()); i != termSet.end();
         ++i)
    {
      Trace("fp-collectModelValues")
          << "TheoryFp::collectModelValues(): termSet " << *i << std::endl;
    }
  }
  NodeManager* nm = nodeManager();
  for (const Node& node : termSet)
  {
    TypeNode t = node.getType();
    if ((!t.isRoundingMode() && !t.isFloatingPoint()) || !this->isLeaf(node))
    {
      continue;
    }

    Trace("fp-collectModelValues")
        << "TheoryFp::collectModelValues(): " << node << std::endl;

    Node wordBlasted = d_wordBlaster->getValue(node);
    // We only assign the value if the FpWordBlaster actually has one, that is,
    // if FpWordBlaster::getValue() does not return a null node.
    if (!wordBlasted.isNull() && !m->assertEquality(node, wordBlasted, true))
    {
      Trace("fp-collectModelValues")
          << "TheoryFp::collectModelValues(): ... not converted" << std::endl;
      return false;
    }

    if (Configuration::isAssertionBuild() && isLeaf(node) && !node.isConst()
        && node.getType().isFloatingPoint())
    {
      // Check that the equality engine has asssigned values to all the
      // components of `node` except `(sign node)` (the sign component is
      // assignable, meaning that the model builder can pick an arbitrary value
      // for it if it hasn't been assigned in the equality engine).
      Node compNaN = nm->mkNode(Kind::FLOATINGPOINT_COMPONENT_NAN, node);
      Node compInf = nm->mkNode(Kind::FLOATINGPOINT_COMPONENT_INF, node);
      Node compZero = nm->mkNode(Kind::FLOATINGPOINT_COMPONENT_ZERO, node);
      Node compExponent =
          nm->mkNode(Kind::FLOATINGPOINT_COMPONENT_EXPONENT, node);
      Node compSignificand =
          nm->mkNode(Kind::FLOATINGPOINT_COMPONENT_SIGNIFICAND, node);

      eq::EqualityEngine* ee = m->getEqualityEngine();
      Assert(ee->hasTerm(compNaN));
      Assert(ee->hasTerm(compInf));
      Assert(ee->hasTerm(compZero));
      TNode rCompNaN = ee->getRepresentative(compNaN);
      TNode rCompInf = ee->getRepresentative(compInf);
      TNode rCompZero = ee->getRepresentative(compZero);
      Assert(rCompNaN.isConst());
      Assert(rCompInf.isConst());
      Assert(rCompZero.isConst());

      Assert(ee->hasTerm(compExponent)
             && ee->getRepresentative(compExponent).isConst());
      Assert(ee->hasTerm(compSignificand));
      Assert(ee->getRepresentative(compSignificand).isConst());

      // At most one of the flags (NaN, inf, zero) can be set
      Node one = nm->mkConst(BitVector(1U, 1U));
      Assert((rCompNaN == one ? 1 : 0) + (rCompInf == one ? 1 : 0)
                 + (rCompZero == one ? 1 : 0)
             <= 1);
    }
  }

  return true;
}

Node TheoryFp::purifyArgument(TNode n)
{
  if (n.getNumChildren() == 0)
  {
    return n;
  }
  SkolemManager* sm = nodeManager()->getSkolemManager();
  Node sk = sm->mkPurifySkolem(n);
  if (d_purifiedArgs.insert(n))
  {
    handleLemma(n.eqNode(sk), InferenceId::FP_REGISTER_TERM);
  }
  return sk;
}

TheoryFp::Statistics::Statistics(StatisticsRegistry& reg,
                                 const std::string& name)
    : d_abstractionUnusableValues(
          reg.registerInt(name + "NumAbstractionUnusableValues")),
      d_abstractionInconsistentValues(
          reg.registerInt(name + "NumAbstractionInconsistentValues")),
      d_abstractionNoProgress(
          reg.registerInt(name + "NumAbstractionNoProgress"))
{
}

}  // namespace fp
}  // namespace theory
}  // namespace cvc5::internal
