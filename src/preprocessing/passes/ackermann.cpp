/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Ackermannization preprocessing pass.
 *
 * This implements the Ackermannization preprocessing pass, which enables
 * very limited theory combination support for eager bit-blasting via
 * Ackermannization. It reduces constraints over the combination of the
 * theories of fixed-size bit-vectors and uninterpreted functions as
 * described in
 *   Liana Hadarean, An Efficient and Trustworthy Theory Solver for
 *   Bit-vectors in Satisfiability Modulo Theories.
 *   https://cs.nyu.edu/media/publications/hadarean_liana.pdf
 */

#include "preprocessing/passes/ackermann.h"

#include <cmath>

#include "base/check.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "options/base_options.h"
#include "options/options.h"
#include "options/smt_options.h"
#include "preprocessing/assertion_pipeline.h"
#include "preprocessing/preprocessing_pass_context.h"
#include "proof/proof.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_node_manager.h"
#include "smt/logic_exception.h"

using namespace cvc5::internal;
using namespace cvc5::internal::theory;

namespace cvc5::internal {
namespace preprocessing {
namespace passes {

/* -------------------------------------------------------------------------- */

namespace {

/**
 * Add the proof of the Ackermann lemma
 *   (=> (and (= a_1 b_1) ... (= a_n b_n)) (= (f a_1 ... a_n) (f b_1 ... b_n)))
 * to cdp, which is by congruence under the scope of the equalities between
 * arguments.
 *
 * Note that the proof is constructed independently and added to cdp as a
 * single proof of the lemma. We do not add its intermediate steps to cdp,
 * since cdp is shared among all lemmas: the premise of one lemma, e.g.
 * (= (f a) (f b)), may be the conclusion of the congruence step of another,
 * which would lead to open proofs when the two are linked.
 */
void addLemmaProof(CDProof* cdp,
                   const Node& app,
                   const std::vector<Node>& eqs,
                   const Node& funcEq,
                   const Node& lemma)
{
  ProofNodeManager* pnm = cdp->getManager();
  std::vector<std::shared_ptr<ProofNode>> premises;
  for (const Node& eq : eqs)
  {
    premises.push_back(pnm->mkAssume(eq));
  }
  std::vector<Node> cargs;
  ProofRule cr = expr::getCongRule(app, cargs);
  std::shared_ptr<ProofNode> pcong = pnm->mkNode(cr, premises, cargs, funcEq);
  std::shared_ptr<ProofNode> pscope =
      pnm->mkNode(ProofRule::SCOPE, {pcong}, eqs, lemma);
  cdp->addProof(pscope, CDPOverwrite::ASSUME_ONLY, false);
}

void addLemmaForPair(TNode args1,
                     TNode args2,
                     CVC5_UNUSED const TNode func,
                     AssertionPipeline* assertionsToPreprocess,
                     NodeManager* nm,
                     CDProof* cdp)
{
  Node args_eq;

  if (args1.getKind() == Kind::APPLY_UF)
  {
    Assert(args1.getOperator() == func);
    Assert(args2.getKind() == Kind::APPLY_UF && args2.getOperator() == func);
    Assert(args1.getNumChildren() == args2.getNumChildren());
    Assert(args1.getNumChildren() >= 1);

    std::vector<Node> eqs(args1.getNumChildren());

    for (unsigned i = 0, n = args1.getNumChildren(); i < n; ++i)
    {
      eqs[i] = nm->mkNode(Kind::EQUAL, args1[i], args2[i]);
    }
    if (eqs.size() >= 2)
    {
      args_eq = nm->mkNode(Kind::AND, eqs);
    }
    else
    {
      args_eq = eqs[0];
    }

    // add consistency lemma
    Node func_eq = nm->mkNode(Kind::EQUAL, args1, args2);
    Node lemma = nm->mkNode(Kind::IMPLIES, args_eq, func_eq);
    if (cdp != nullptr)
    {
      addLemmaProof(cdp, args1, eqs, func_eq, lemma);
    }
    assertionsToPreprocess->push_back(
        lemma, false, cdp, TrustId::PREPROCESS_ACKERMANN_LEMMA);
  }
  else
  {
    Assert(args1.getKind() == Kind::SELECT && args1.getOperator() == func);
    Assert(args2.getKind() == Kind::SELECT && args2.getOperator() == func);
    Assert(args1.getNumChildren() == 2);
    Assert(args2.getNumChildren() == 2);
    // add consistency lemma only if types match
    if (CVC5_EQUAL(args1.getType(), args2.getType())
        && CVC5_EQUAL(args1[1].getType(), args2[1].getType()))
    {
      std::vector<Node> eqs{nm->mkNode(Kind::EQUAL, args1[0], args2[0]),
                            nm->mkNode(Kind::EQUAL, args1[1], args2[1])};
      args_eq = nm->mkNode(Kind::AND, eqs);
      Node func_eq = nm->mkNode(Kind::EQUAL, args1, args2);
      Node lemma = nm->mkNode(Kind::IMPLIES, args_eq, func_eq);
      if (cdp != nullptr)
      {
        addLemmaProof(cdp, args1, eqs, func_eq, lemma);
      }
      assertionsToPreprocess->push_back(
          lemma, false, cdp, TrustId::PREPROCESS_ACKERMANN_LEMMA);
    }
  }
}

void storeFunctionAndAddLemmas(TNode func,
                               TNode term,
                               FunctionToArgsMap& fun_to_args,
                               SubstitutionMap& fun_to_skolem,
                               AssertionPipeline* assertions,
                               NodeManager* nm,
                               std::vector<TNode>* vec,
                               CDProof* cdp)
{
  if (fun_to_args.find(func) == fun_to_args.end())
  {
    fun_to_args.insert(make_pair(func, TNodeSet()));
  }
  TNodeSet& set = fun_to_args[func];
  if (set.find(term) == set.end())
  {
    SkolemManager* sm = nm->getSkolemManager();
    Node skolem = sm->mkPurifySkolem(term);
    for (const auto& t : set)
    {
      addLemmaForPair(t, term, func, assertions, nm, cdp);
    }
    fun_to_skolem.addSubstitution(term, skolem);
    set.insert(term);
    /* Add the arguments of term (newest element in set) to the vector, so that
     * collectFunctionsAndLemmas will process them as well.
     * This is only needed if the set has at least two elements
     * (otherwise, no lemma is generated).
     * Therefore, we defer this for term in case it is the first element in the
     * set*/
    if (set.size() == 2)
    {
      for (TNode elem : set)
      {
        vec->insert(vec->end(), elem.begin(), elem.end());
      }
    }
    else if (set.size() > 2)
    {
      vec->insert(vec->end(), term.begin(), term.end());
    }
  }
}

/* We only add top-level applications of functions.
 * For example: when we see "f(g(x))", we do not add g as a function and x as a
 * parameter.
 * Instead, we only include f as a function and g(x) as a parameter.
 * However, if we see g(x) later on as a top-level application, we will add it
 * as well.
 * Another example: for the formula f(g(x))=f(g(y)),
 * we first only add f as a function and g(x),g(y) as arguments.
 * storeFunctionAndAddLemmas will then add the constraint g(x)=g(y) ->
 * f(g(x))=f(g(y)).
 * Now that we see g(x) and g(y), we explicitly add them as well. */
void collectFunctionsAndLemmas(NodeManager* nm,
                               FunctionToArgsMap& fun_to_args,
                               SubstitutionMap& fun_to_skolem,
                               std::vector<TNode>* vec,
                               AssertionPipeline* assertions,
                               CDProof* cdp)
{
  TNodeSet seen;
  TNode term;
  while (!vec->empty())
  {
    term = vec->back();
    vec->pop_back();
    if (seen.find(term) == seen.end())
    {
      TNode func;
      if (term.getKind() == Kind::APPLY_UF || term.getKind() == Kind::SELECT)
      {
        storeFunctionAndAddLemmas(term.getOperator(),
                                  term,
                                  fun_to_args,
                                  fun_to_skolem,
                                  assertions,
                                  nm,
                                  vec,
                                  cdp);
      }
      else if (term.getKind() == Kind::STORE)
      {
        throw LogicException("Ackermannization is not supported for kind: "
                             + kindToString(term.getKind()));
      }
      else
      {
        /* add children to the vector, so that they are processed later */
        for (TNode n : term)
        {
          vec->push_back(n);
        }
      }
      seen.insert(term);
    }
  }
}

}  // namespace

/* -------------------------------------------------------------------------- */

/* Given a minimum capacity for an uninterpreted sort, return the size of the
 * new BV type */
size_t getBVSkolemSize(size_t capacity)
{
  return static_cast<size_t>(log2(capacity)) + 1;
}

/* Given the lowest capacity requirements for each uninterpreted sort, assign
 * a sufficient bit-vector size.
 * Populate usVarsToBVVars so that it maps variables with uninterpreted sort to
 * the fresh skolem BV variables. variables */
void collectUSortsToBV(NodeManager* nm,
                       const std::unordered_set<TNode>& vars,
                       const USortToBVSizeMap& usortCardinality,
                       SubstitutionMap& usVarsToBVVars)
{
  for (TNode var : vars)
  {
    TypeNode type = var.getType();
    size_t size = getBVSkolemSize(usortCardinality.at(type));
    Node skolem =
        NodeManager::mkDummySkolem("ackermann.bv", nm->mkBitVectorType(size));
    usVarsToBVVars.addSubstitution(var, skolem);
  }
}

/* This function returns the list of terms with uninterpreted sort in the
 * formula represented by assertions. */
std::unordered_set<TNode> getVarsWithUSorts(AssertionPipeline* assertions)
{
  std::unordered_set<TNode> res;

  for (const Node& assertion : assertions->ref())
  {
    std::unordered_set<Node> vars;
    expr::getVariables(assertion, vars);

    for (const Node& var : vars)
    {
      if (var.getType().isUninterpretedSort())
      {
        res.insert(var);
      }
    }
  }

  return res;
}

/* This is the top level of converting uninterpreted sorts to bit-vectors.
 * We count the number of different variables for each uninterpreted sort.
 * Then for each sort, we will assign a new bit-vector type with a sufficient
 * size. The size is calculated to have enough capacity, that can accommodate
 * the variables occured in the original formula. At the end, all variables of
 * uninterpreted sorts will be converted into Skolem variables of BV */
void usortsToBitVectors(NodeManager* nm,
                        const LogicInfo& d_logic,
                        AssertionPipeline* assertions,
                        USortToBVSizeMap& usortCardinality,
                        SubstitutionMap& usVarsToBVVars)
{
  std::unordered_set<TNode> toProcess = getVarsWithUSorts(assertions);

  if (toProcess.size() > 0)
  {
    /* the current version only supports BV for removing uninterpreted sorts */
    if (!d_logic.isTheoryEnabled(theory::THEORY_BV))
    {
      return;
    }

    for (TNode term : toProcess)
    {
      TypeNode type = term.getType();
      /* Update the counts for each uninterpreted sort.
       * For non-existing keys, C++ will create a new element for it, which has
       * a default 0 value, before incrementing by 1. */
      usortCardinality[type] = usortCardinality[type] + 1;
    }

    collectUSortsToBV(nm, toProcess, usortCardinality, usVarsToBVVars);

    for (size_t i = 0, size = assertions->size(); i < size; ++i)
    {
      Node old = (*assertions)[i];
      Node newA = usVarsToBVVars.apply((*assertions)[i]);
      if (newA != old)
      {
        assertions->replace(i, newA, nullptr, TrustId::PREPROCESS_ACKERMANN);
        Trace("uninterpretedSorts-to-bv")
            << "  " << old << " => " << (*assertions)[i] << "\n";
      }
    }
  }
}

/* -------------------------------------------------------------------------- */

Ackermann::Ackermann(PreprocessingPassContext* preprocContext)
    : PreprocessingPass(preprocContext, "ackermann"),
      d_funcToSkolem(userContext()),
      d_usVarsToBVVars(userContext()),
      d_logic(logicInfo()),
      d_proof(options().smt.produceProofs
                  ? new CDProof(d_env, userContext(), "Ackermann::proof")
                  : nullptr)
{
}

PreprocessingPassResult Ackermann::applyInternal(
    AssertionPipeline* assertionsToPreprocess)
{
  AlwaysAssert(!options().base.incrementalSolving);

  /* collect all function applications and generate consistency lemmas
   * accordingly */
  std::vector<TNode> to_process;
  for (const Node& a : assertionsToPreprocess->ref())
  {
    to_process.push_back(a);
  }
  collectFunctionsAndLemmas(nodeManager(),
                            d_funcToArgs,
                            d_funcToSkolem,
                            &to_process,
                            assertionsToPreprocess,
                            d_proof.get());

  /* replace applications of UF by skolems */
  // FIXME for model building, github issue #1901
  for (unsigned i = 0, size = assertionsToPreprocess->size(); i < size; ++i)
  {
    assertionsToPreprocess->replace(
        i,
        d_funcToSkolem.apply((*assertionsToPreprocess)[i]),
        nullptr,
        TrustId::PREPROCESS_ACKERMANN);
  }

  // the replacement of uninterpreted sorts by bit-vectors below does not have
  // proof support
  if (options().base.safeMode == options::SafeMode::SAFE
      && d_logic.isTheoryEnabled(theory::THEORY_BV)
      && !getVarsWithUSorts(assertionsToPreprocess).empty())
  {
    throw SafeLogicException(
        "Ackermannization of uninterpreted sorts to bit-vectors (e.g. as "
        "enabled by eager bit-blasting) is not supported in safe mode.");
  }

  /* replace uninterpreted sorts with bit-vectors */
  usortsToBitVectors(nodeManager(),
                     d_logic,
                     assertionsToPreprocess,
                     d_usortCardinality,
                     d_usVarsToBVVars);

  return PreprocessingPassResult::NO_CONFLICT;
}

/* -------------------------------------------------------------------------- */

}  // namespace passes
}  // namespace preprocessing
}  // namespace cvc5::internal
