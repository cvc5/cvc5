/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The solver for SMT queries in an SolverEngine.
 */

#include "smt/smt_solver.h"

#include "base/modal_exception.h"
#include "options/arith_options.h"
#include "options/arrays_options.h"
#include "options/bags_options.h"
#include "options/base_options.h"
#include "options/datatypes_options.h"
#include "options/ff_options.h"
#include "options/fp_options.h"
#include "options/main_options.h"
#include "options/sets_options.h"
#include "options/smt_options.h"
#include "preprocessing/assertion_pipeline.h"
#include "prop/prop_engine.h"
#include "smt/assertions.h"
#include "smt/env.h"
#include "smt/illegal_checker.h"
#include "smt/logic_exception.h"
#include "smt/preprocessor.h"
#include "smt/proof_manager.h"
#include "smt/solver_engine_stats.h"
#include "theory/logic_info.h"
#include "theory/theory_engine.h"
#include "theory/theory_traits.h"

using namespace std;

namespace cvc5::internal {
namespace smt {

SmtSolver::SmtSolver(Env& env, SolverEngineStatistics& stats)
    : EnvObj(env),
      d_pp(env, stats),
      d_asserts(env),
      d_stats(stats),
      d_theoryEngine(nullptr),
      d_propEngine(nullptr),
      d_ppAssertions(userContext()),
      d_ppSkolemMap(userContext())
{
}

SmtSolver::~SmtSolver() {}

void SmtSolver::finishInit()
{
  if (d_illegalChecker == nullptr)
  {
    d_illegalChecker = std::make_unique<IllegalChecker>(d_env);
  }
  // We have mutual dependency here, so we add the prop engine to the theory
  // engine later (it is non-essential there)
  d_theoryEngine.reset(new TheoryEngine(d_env));

  // Add the theories
  for (theory::TheoryId id = theory::THEORY_FIRST; id < theory::THEORY_LAST;
       ++id)
  {
    theory::TheoryConstructor::addTheory(d_theoryEngine.get(), id);
  }
  // Add the proof checkers for each theory
  ProofNodeManager* pnm = d_env.getProofNodeManager();
  if (pnm)
  {
    // reset the rule checkers
    pnm->getChecker()->reset();
    // add rule checkers from the theory engine
    d_theoryEngine->initializeProofChecker(pnm->getChecker());
  }
  Trace("smt-debug") << "Making prop engine..." << std::endl;
  /* force destruction of referenced PropEngine to enforce that statistics
   * are unregistered by the obsolete PropEngine object before registered
   * again by the new PropEngine object */
  d_propEngine.reset(nullptr);
  d_propEngine.reset(new prop::PropEngine(d_env, d_theoryEngine.get()));

  Trace("smt-debug") << "Setting up theory engine..." << std::endl;
  d_theoryEngine->setPropEngine(getPropEngine());
  Trace("smt-debug") << "Finishing init for theory engine..." << std::endl;
  d_theoryEngine->finishInit();
  d_propEngine->finishInit();
  finishInitPreprocessor();

  if (options().proof.proofLog)
  {
    smt::PfManager* pm = d_env.getProofManager();
    if (pm != nullptr)
    {
      // Logs proofs on the base output stream of the solver
      pm->startProofLogging(options().base.out, d_asserts);
    }
  }
}

void SmtSolver::resetAssertions()
{
  d_asserts.setAssumptions({});
  d_pp.clearLearnedLiterals();
  if (!options().base.incrementalSolving)
  {
    // The theories may maintain query-dependent data outside of the user
    // context (e.g., the instantiation trie). Recreate them in this case.
    d_pp.cleanup();
    d_propEngine.reset(nullptr);
    d_theoryEngine.reset(nullptr);
    finishInit();
    return;
  }

  /* Create new PropEngine.
   * First force destruction of referenced PropEngine to enforce that
   * statistics are unregistered by the obsolete PropEngine object before
   * registered again by the new PropEngine object */
  d_propEngine.reset(nullptr);
  d_propEngine.reset(new prop::PropEngine(d_env, d_theoryEngine.get()));
  d_theoryEngine->setPropEngine(getPropEngine());
  // Notice that we do not reset TheoryEngine, nor does it require calling
  // finishInit again. In particular, TheoryEngine::finishInit does not
  // depend on knowing the associated PropEngine.
  d_propEngine->finishInit();
  // must reset the preprocessor as well
  finishInitPreprocessor();
}

void SmtSolver::interrupt()
{
  if (d_propEngine != nullptr)
  {
    d_propEngine->interrupt();
  }
  if (d_theoryEngine != nullptr)
  {
    d_theoryEngine->interrupt();
  }
}

void SmtSolver::setAssumptions(const std::vector<Node>& assumptions)
{
  checkUsable();
  d_asserts.refresh();
  d_illegalChecker->checkAssertions(d_asserts);
  if (!assumptions.empty())
  {
    // A rejected assumption must leave both the assertion list and the
    // legality cache unchanged for the next query.
    context::Context::ScopedPush validationScope(userContext());
    d_asserts.setAssumptions(assumptions);
    d_illegalChecker->checkAssertions(d_asserts);
  }
  d_asserts.setAssumptions(assumptions);
}

Result SmtSolver::checkSatInternal()
{
  checkUsable();
  try
  {
    return d_propEngine->checkSat();
  }
  catch (const Exception&)
  {
    // Other exceptions, e.g. from a user plugin, only interrupt the search,
    // since the trail is reset before the next call.
    recordFailure();
    throw;
  }
}

void SmtSolver::preprocess(preprocessing::AssertionPipeline& ap)
{
  checkUsable();
  // A push or another operation may preprocess assertions without starting a
  // query. Validate the inputs before such an operation can mutate the solver.
  d_illegalChecker->checkAssertions(d_asserts);
  TimerStat::CodeTimer paTimer(d_stats.d_processAssertionsTime);
  d_env.getResourceManager()->spendResource(Resource::PreprocessStep);

  try
  {
    d_pp.process(ap);
  }
  catch (...)
  {
    // The assertions in ap were already taken from the assertion list, so
    // after any error they would be missing from later queries.
    recordFailure();
    throw;
  }

  // end: INVARIANT to maintain: no reordering of assertions or
  // introducing new ones
}

void SmtSolver::assertToInternal(preprocessing::AssertionPipeline& ap,
                                 bool isAssumptions)
{
  checkUsable();
  // carry information about soundness to the theory engine we are sending to
  if (ap.isRefutationUnsound())
  {
    d_theoryEngine->setRefutationUnsound(theory::IncompleteId::PREPROCESSING);
  }
  // get the assertions
  const std::vector<Node>& assertions = ap.ref();
  preprocessing::IteSkolemMap& ism = ap.getIteSkolemMap();
  // assert to prop engine, which will convert to CNF
  d_env.verbose(2) << "converting to CNF..." << endl;
  try
  {
    d_propEngine->assertInputFormulas(assertions, ism, isAssumptions);
  }
  catch (...)
  {
    // As in preprocess, the assertions in ap would otherwise be lost.
    recordFailure();
    throw;
  }

  // It is important to distinguish the input assertions from the skolem
  // definitions, as the decision justification heuristic treates the latter
  // specially. Note that we don't pass the preprocess learned literals
  // d_pp.getLearnedLiterals() here, since they may not exactly correspond
  // to the actual preprocessed learned literals, as the input may have
  // undergone further preprocessing.
  // if we can deep restart, we always remember the preprocessed formulas,
  // which are the basis for the next check-sat.
  if (trackPreprocessedAssertions())
  {
    // incompatible with global negation
    Assert(!options().quantifiers.globalNegate);
    theory::SubstitutionMap& sm = d_env.getTopLevelSubstitutions().get();
    size_t startIndex = d_ppAssertions.size();
    // remember the assertions and Skolem mapping
    for (const Node& a : assertions)
    {
      d_ppAssertions.push_back(a);
    }
    for (const std::pair<const size_t, Node>& k : ism)
    {
      // optimization: skip skolems that were eliminated in preprocessing
      if (sm.hasSubstitution(k.second))
      {
        continue;
      }
      size_t newIndex = k.first + startIndex;
      d_ppSkolemMap[newIndex] = k.second;
    }
  }
}

const context::CDList<Node>& SmtSolver::getPreprocessedAssertions() const
{
  return d_ppAssertions;
}

const context::CDHashMap<size_t, Node>& SmtSolver::getPreprocessedSkolemMap()
    const
{
  return d_ppSkolemMap;
}

bool SmtSolver::trackPreprocessedAssertions() const
{
  return options().smt.deepRestartMode != options::DeepRestartMode::NONE
         || options().smt.produceProofs;
}

TheoryEngine* SmtSolver::getTheoryEngine() { return d_theoryEngine.get(); }

prop::PropEngine* SmtSolver::getPropEngine() { return d_propEngine.get(); }

theory::QuantifiersEngine* SmtSolver::getQuantifiersEngine()
{
  Assert(d_theoryEngine != nullptr);
  return d_theoryEngine->getQuantifiersEngine();
}

Preprocessor* SmtSolver::getPreprocessor() { return &d_pp; }

Assertions& SmtSolver::getAssertions() { return d_asserts; }

void SmtSolver::checkUsable() const
{
  if (d_failed)
  {
    throw ModalException(
        "Cannot use this solver, since a previous call failed with an error "
        "that is not recoverable.");
  }
}

void SmtSolver::recordFailure()
{
  d_failed = true;
  resetTrail();
}

void SmtSolver::pushPropContext()
{
  TimerStat::CodeTimer pushPopTimer(d_stats.d_pushPopTime);
  Assert(d_propEngine != nullptr);
  d_propEngine->push();
}

void SmtSolver::popPropContext()
{
  TimerStat::CodeTimer pushPopTimer(d_stats.d_pushPopTime);
  Assert(d_propEngine != nullptr);
  d_propEngine->pop();
}

void SmtSolver::resetTrail()
{
  Assert(d_propEngine != nullptr);
  d_propEngine->resetTrail();
}

void SmtSolver::finishInitPreprocessor()
{
  // determine if we are assigning a preprocess proof generator here
  smt::PfManager* pm = d_env.getProofManager();
  smt::PreprocessProofGenerator* pppg = nullptr;
  if (pm != nullptr)
  {
    pppg = pm->getPreprocessProofGenerator();
  }
  d_pp.finishInit(d_theoryEngine.get(), d_propEngine.get(), pppg);
}

}  // namespace smt
}  // namespace cvc5::internal
