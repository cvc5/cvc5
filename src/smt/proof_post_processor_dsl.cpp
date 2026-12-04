/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The module for post-processing proof nodes for DSL rewrite reconstruction.
 */

#include "smt/proof_post_processor_dsl.h"

#include "options/base_options.h"
#include "options/smt_options.h"
#include "proof/proof_ensure_closed.h"
#include "proof/proof_node_algorithm.h"
#include "smt/env.h"

using namespace cvc5::internal::theory;

namespace cvc5::internal {
namespace smt {

ProofPostprocessDsl::ProofPostprocessDsl(Env& env, rewriter::RewriteDb* rdb)
    : EnvObj(env), d_rdbPc(env, rdb)
{
  d_true = nodeManager()->mkConst(true);
  d_tmode = (options().proof.proofGranularityMode
             == options::ProofGranularityMode::DSL_REWRITE_STRICT)
                ? rewriter::TheoryRewriteMode::RESORT
                : rewriter::TheoryRewriteMode::STANDARD;
}

void ProofPostprocessDsl::reconstruct(
    std::vector<std::shared_ptr<ProofNode>>& pfs)
{
  if (pfs.empty())
  {
    return;
  }
  Trace("pp-dsl") << "Reconstruct proofs for " << pfs.size()
                  << " trusted steps..." << std::endl;
  // Run an updater for this callback. We do subproof merging, as we may
  // encounter "subgoals" of theory rewrites that are the same. Moreover,
  // since subproof merging is only in scope for a single run of an updater,
  // we tie the proofs in pfs together with an AND_INTRO step, if necessary.
  d_traversing.clear();
  ProofNodeUpdater pnu(d_env, *this, true);
  std::shared_ptr<ProofNode> pfn;
  if (pfs.size() > 1)
  {
    ProofNodeManager* pnm = d_env.getProofNodeManager();
    pfn = pnm->mkNode(ProofRule::AND_INTRO, pfs, {});
  }
  else
  {
    pfn = pfs[0];
  }
  Trace("pp-dsl-process") << "BEGIN update" << std::endl;
  pnu.process(pfn);
  Trace("pp-dsl-process") << "END update" << std::endl;
}

bool ProofPostprocessDsl::shouldUpdate(std::shared_ptr<ProofNode> pn,
                                       CVC5_UNUSED const std::vector<Node>& fa,
                                       bool& continueUpdate)
{
  ProofRule id = pn->getRule();
  continueUpdate = true;
  // we should update if we
  // - Have rule TRUST or TRUST_THEORY_REWRITE,
  // - We have no premises
  // - We are not already recursively expanding >= 3 steps of the above form.
  // We check for the third criteria by tracking a d_traversing vector.
  if ((id == ProofRule::TRUST || id == ProofRule::TRUST_THEORY_REWRITE)
      && pn->getChildren().empty() && d_traversing.size() < 3)
  {
    Trace("pp-dsl-process") << "...push " << pn.get() << std::endl;
    // note that we may be pushing pn more than once, if it is updated from a
    // trust step to another trust step.
    d_traversing.push_back(pn);
    return true;
  }
  return false;
}

void ProofPostprocessDsl::finalize(std::shared_ptr<ProofNode> pn)
{
  // clean up d_traversing at post-traversal
  // note we may have pushed multiple copies of pn consecutively if a proof
  // was updated to another trust step.
  while (!d_traversing.empty() && d_traversing.back() == pn)
  {
    Trace("pp-dsl-process") << "...pop " << pn.get() << std::endl;
    d_traversing.pop_back();
  }
}

bool ProofPostprocessDsl::update(Node res,
                                 ProofRule id,
                                 CVC5_UNUSED const std::vector<Node>& children,
                                 const std::vector<Node>& args,
                                 CDProof* cdp,
                                 bool& continueUpdate)
{
  continueUpdate = false;
  Assert(id == ProofRule::TRUST || id == ProofRule::TRUST_THEORY_REWRITE);
  Assert(children.empty());
  Assert(!res.isNull());
  bool reqTrueElim = false;
  // if not an equality, make (= res true).
  if (res.getKind() != Kind::EQUAL)
  {
    res = res.eqNode(d_true);
    reqTrueElim = true;
  }
  TheoryId tid = THEORY_LAST;
  MethodId mid = MethodId::RW_REWRITE;
  rewriter::TheoryRewriteMode tm = d_tmode;
  Trace("pp-dsl") << "Prove " << res << " from " << tid << " / " << mid
                  << ", in mode " << tm << std::endl;
  Trace("pp-dsl") << "...proof rule " << id << std::endl;
  // if theory rewrite, get diagnostic information
  if (id == ProofRule::TRUST_THEORY_REWRITE)
  {
    builtin::BuiltinProofRuleChecker::getTheoryId(args[1], tid);
    getMethodId(args[2], mid);
  }
  else if (id == ProofRule::TRUST)
  {
    TrustId trid;
    getTrustId(args[0], trid);
    Trace("pp-dsl") << "...trust id " << trid << std::endl;
    if (trid == TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE)
    {
      // If we are MACRO_THEORY_REWRITE_RCONS_SIMPLE, we do not use
      // theory rewrites. This policy ensures that macro theory rewrites are
      // disabled on rewrites which we use for their own reconstruction.
      tm = rewriter::TheoryRewriteMode::NEVER;
    }
  }
  int64_t recLimit = options().proof.proofRewriteRconsRecLimit;
  int64_t stepLimit = options().proof.proofRewriteRconsStepLimit;
  // Attempt to reconstruct the proof of the equality into cdp using the
  // rewrite database proof reconstructor.
  // We record the subgoals in d_subgoals.
  bool success = d_rdbPc.prove(cdp, res[0], res[1], recLimit, stepLimit, tm);
  if (!success && id == ProofRule::TRUST_THEORY_REWRITE)
  {
    // The right hand side of a theory rewrite may not be in rewritten form,
    // e.g. if it is an arithmetic sum whose summands are ordered based on
    // node identifiers of terms that were since garbage collected and
    // recreated. In this case, if both sides rewrite to the same term, we
    // split the step into two theory rewrites to that term, which are
    // processed further when continuing the update below.
    Node rr = rewrite(res[1]);
    if (rr != res[1] && rewrite(res[0]) == rr)
    {
      Trace("pp-dsl") << "...split via rewritten form " << rr << std::endl;
      Node eq1 = res[0].eqNode(rr);
      Node eq2 = res[1].eqNode(rr);
      cdp->addStep(eq1, id, {}, {eq1, args[1], args[2]});
      cdp->addStep(eq2, id, {}, {eq2, args[1], args[2]});
      Node eq2s = rr.eqNode(res[1]);
      cdp->addStep(eq2s, ProofRule::SYMM, {eq2}, {});
      cdp->addStep(res, ProofRule::TRANS, {eq1, eq2s}, {});
      success = true;
    }
  }
  if (success)
  {
    // we will update this again, in case the elaboration introduced
    // new trust steps
    continueUpdate = true;
    // If we made (= res true) above, conclude the original res.
    if (reqTrueElim)
    {
      cdp->addStep(res[0], ProofRule::TRUE_ELIM, {res}, {});
      res = res[0];
    }
    Trace("check-dsl") << "Check closed..." << std::endl;
    pfgEnsureClosed(options(), res, cdp, "check-dsl", "check dsl");
    // if successful, we update the proof
    return true;
  }
  // clean up traversing, since we are setting continueUpdate to false
  Assert(!d_traversing.empty());
  Trace("pp-dsl-process") << "...pop due to fail " << d_traversing.back().get()
                          << std::endl;
  d_traversing.pop_back();
  // otherwise no update
  return false;
}

}  // namespace smt
}  // namespace cvc5::internal
