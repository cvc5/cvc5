/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The module for storing assertions for an SMT engine.
 */

#include "smt/assertions.h"

#include <sstream>

#include "base/modal_exception.h"
#include "expr/elim_shadow_converter.h"
#include "expr/node_algorithm.h"
#include "expr/subtype_elim_node_converter.h"
#include "options/base_options.h"
#include "options/expr_options.h"
#include "options/language.h"
#include "options/smt_options.h"
#include "proof/lazy_proof.h"
#include "proof/method_id.h"
#include "proof/proof_node_algorithm.h"
#include "smt/env.h"
#include "theory/builtin/proof_checker.h"
#include "theory/trust_substitutions.h"
#include "util/result.h"

using namespace cvc5::internal::theory;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace smt {

Assertions::Assertions(Env& env)
    : EnvObj(env),
      d_assertionList(userContext()),
      d_assertionListDefs(userContext()),
      d_globalDefineFunLemmasIndex(userContext(), 0),
      d_defQuant(userContext()),
      d_inputForm(userContext())
{
}

Assertions::~Assertions() {}

void Assertions::refresh()
{
  // Global definitions are asserted now to ensure they always exist. This is
  // done at the beginning of preprocessing, to ensure that definitions take
  // priority over, e.g. solving during preprocessing. See issue #7479.
  size_t numGlobalDefs = d_globalDefineFunLemmas.size();
  for (size_t i = d_globalDefineFunLemmasIndex.get(); i < numGlobalDefs; i++)
  {
    addFormula(d_globalDefineFunLemmas[i], true, false);
  }
  d_globalDefineFunLemmasIndex = numGlobalDefs;
}

void Assertions::setAssumptions(const std::vector<Node>& assumptions)
{
  d_assumptions.clear();
  d_assumptions = assumptions;

  for (const Node& n : d_assumptions)
  {
    // Ensure expr is type-checked at this point.
    ensureBoolean(n);
    addFormula(n, false, false);
  }
}

void Assertions::assertFormula(const Node& n)
{
  ensureBoolean(n);
  bool maybeHasFv = language::isLangSygus(options().base.inputLanguage);
  addFormula(n, false, maybeHasFv);
}

std::vector<Node>& Assertions::getAssumptions() { return d_assumptions; }

void Assertions::setInputForm(const Node& n, const Node& orig)
{
  d_inputForm.insert(n, orig);
}

void Assertions::convertToInputForms(std::vector<Node>& ns) const
{
  for (Node& n : ns)
  {
    auto it = d_inputForm.find(n);
    if (it != d_inputForm.end())
    {
      n = it->second;
    }
  }
}

const context::CDList<Node>& Assertions::getAssertionList() const
{
  return d_assertionList;
}

const context::CDList<Node>& Assertions::getAssertionListDefinitions() const
{
  return d_assertionListDefs;
}

Node Assertions::getDefinitionQuant(const Node& def) const
{
  auto it = d_defQuant.find(def);
  return it != d_defQuant.end() ? it->second : Node::null();
}

std::unordered_set<Node> Assertions::getCurrentAssertionListDefitions() const
{
  std::unordered_set<Node> defSet;
  for (const Node& a : d_assertionListDefs)
  {
    defSet.insert(a);
  }
  return defSet;
}

void Assertions::addFormula(TNode n, bool isFunDef, bool maybeHasFv)
{
  // Ensure that an assertion does not contain free variables. We check this
  // before the assertion is added, and before the case below where an
  // equality may be processed as a definition, which returns early. Function
  // definitions are checked at the end of this method instead.
  if (maybeHasFv && !isFunDef)
  {
    // Note that API users and the smt2 parser may generate assertions with
    // shadowed variables, which are resolved during rewriting. Hence we do not
    // check for this here.
    // We check the assertion after expanding the definitions it uses, since
    // the body of a definition may refer to variables declared by
    // declare-var, see below.
    Node ns = d_env.getTopLevelSubstitutions().apply(n);
    if (expr::hasFreeVar(ns))
    {
      std::stringstream se;
      se << "Cannot process assertion with free variable.";
      if (language::isLangSygus(options().base.inputLanguage))
      {
        // Common misuse of SyGuS is to use top-level assert instead of
        // constraint when defining the synthesis conjecture.
        se << " Perhaps you meant `constraint` instead of `assert`?";
      }
      throw ModalException(se.str().c_str());
    }
  }
  // add to assertion list
  d_assertionList.push_back(n);
  if (n.isConst() && n.getConst<bool>())
  {
    // true, nothing to do
    return;
  }
  Trace("smt") << "Assertions::addFormula(" << n << ", isFunDef = " << isFunDef
               << std::endl;
  // In non-incremental, we treat higher-order equality as define-fun
  if (!options().base.incrementalSolving || isFunDef)
  {
    // if a non-recursive define-fun, just add as a top-level substitution
    if (n.getKind() == Kind::EQUAL && n[0].isVar())
    {
      Trace("smt-define-fun")
          << "Define fun: " << n[0] << " = " << n[1] << std::endl;
      NodeManager* nm = nodeManager();
      TrustSubstitutionMap& tsm = d_env.getTopLevelSubstitutions();
      if (!isFunDef
          && (tsm.get().hasSubstitution(n[0])
              || n[1].getKind() != Kind::LAMBDA))
      {
        return;
      }
      // If it is a lambda, we rewrite the body, otherwise we rewrite itself.
      // For lambdas, we prefer rewriting only the body since we don't want
      // higher-order rewrites (e.g. value normalization) to apply by default.
      TrustNode defRewBody;
      // For efficiency, we only do this if it is a lambda.
      // Note this is important since some benchmarks treat define-fun as a
      // global let. We should not eagerly rewrite in these cases.
      if (n[1].getKind() == Kind::LAMBDA)
      {
        // Rewrite the body of the lambda.
        defRewBody = tsm.applyTrusted(n[1][1], d_env.getRewriter());
      }
      Node defRew = n[1];
      // If we rewrote the body
      if (!defRewBody.isNull())
      {
        // The rewritten form is the rewritten body with original variable list.
        defRew = defRewBody.getNode();
        defRew = nm->mkNode(Kind::LAMBDA, n[1][0], defRew);
      }
      if (expr::hasSubterm(defRew, n[0]))
      {
        return;
      }
      // if we need to track proofs
      if (d_env.isProofProducing())
      {
        // initialize the proof generator if not already done so
        if (d_defFunRewPf == nullptr)
        {
          d_defFunRewPf = std::make_shared<LazyCDProof>(d_env);
        }
        // A define-fun is an assumption in the overall proof, thus
        // we justify the substitution with ASSUME here.
        d_defFunRewPf->addStep(n, ProofRule::ASSUME, {}, {n});
        // In logics that are not higher-order, we instead justify the
        // definition of f by q = forall x. (f x) = t, whose instances are used
        // to expand applications of f, see addDefinition.
        bool defQuant = isFunDef && options().proof.proofDefineFunQuant
                        && !logicInfo().isHigherOrder();
        if (defQuant && n[1].getKind() == Kind::LAMBDA)
        {
          std::vector<Node> fxc{n[0]};
          fxc.insert(fxc.end(), n[1][0].begin(), n[1][0].end());
          Node fx = nm->mkNode(Kind::APPLY_UF, fxc);
          Node q = nm->mkNode(Kind::FORALL, n[1][0], fx.eqNode(n[1][1]));
          d_defFunRewPf->addStep(q, ProofRule::ASSUME, {}, {q});
          d_defQuant[n] = q;
          Node qr = q;
          if (defRew != n[1])
          {
            // rewrite the body of the definition
            Node eqBody = defRewBody.getProven();
            d_defFunRewPf->addLazyStep(eqBody, defRewBody.getGenerator());
            Node eqFx = fx.eqNode(fx);
            d_defFunRewPf->addStep(eqFx, ProofRule::REFL, {}, {fx});
            Node fxr = fx.eqNode(defRew[1]);
            std::vector<Node> cargs;
            ProofRule cr = expr::getCongRule(q[1], cargs);
            Node eqEq = q[1].eqNode(fxr);
            d_defFunRewPf->addStep(eqEq, cr, {eqFx, eqBody}, cargs);
            qr = nm->mkNode(Kind::FORALL, q[0], fxr);
            cargs.clear();
            cr = expr::getCongRule(q, cargs);
            Node eqQ = q.eqNode(qr);
            d_defFunRewPf->addStep(eqQ, cr, {eqEq}, cargs);
            d_defFunRewPf->addStep(qr, ProofRule::EQ_RESOLVE, {q, eqQ}, {});
          }
          // eliminate shadowing, so that qr can be instantiated
          Node qs = ElimShadowNodeConverter::eliminateShadow(qr);
          if (qs != qr)
          {
            Node eqS = qr.eqNode(qs);
            // the step the rewriter uses, which is elaborated to ALPHA_EQUIV
            Node tid = builtin::BuiltinProofRuleChecker::mkTheoryIdNode(
                nm, THEORY_QUANTIFIERS);
            Node mid = mkMethodId(nm, MethodId::RW_REWRITE_THEORY_POST);
            d_defFunRewPf->addStep(
                eqS, ProofRule::TRUST_THEORY_REWRITE, {}, {eqS, tid, mid});
            d_defFunRewPf->addStep(qs, ProofRule::EQ_RESOLVE, {qr, eqS}, {});
          }
          tsm.addDefinition(n[0], qs, d_defFunRewPf.get());
        }
        else if (defQuant)
        {
          // Expand the definitions in the body of definitions with no
          // arguments, since otherwise they are introduced by its substitution.
          auto [t, pf] = tsm.expandDefinitions(defRew, true);
          if (pf != nullptr)
          {
            d_defFunRewPf->addProof(pf);
            d_defFunRewPf->addStep(
                n[0].eqNode(t), ProofRule::TRANS, {n, pf->getResult()}, {});
            defRew = t;
          }
        }
        else if (defRew != n[1])  // If changed, prove the rewrite
        {
          Node eqBody = defRewBody.getProven();
          d_defFunRewPf->addLazyStep(eqBody, defRewBody.getGenerator());
          Node eqRew = n[1].eqNode(defRew);
          Assert(n[1].getKind() == Kind::LAMBDA);
          // congruence over the binder
          std::vector<Node> cargs;
          ProofRule cr = expr::getCongRule(n[1], cargs);
          d_defFunRewPf->addStep(eqRew, cr, {eqBody}, cargs);
          // Proof is:
          //                            ------ from tsm
          //                            t = t'
          // ------------------ ASSUME  -------------------------- CONG
          // n = lambda x. t            lambda x. t = lambda x. t'
          // ------------------------------------------------------ TRANS
          // n = lambda x. t'
          Node eqFinal = n[0].eqNode(defRew);
          d_defFunRewPf->addStep(eqFinal, ProofRule::TRANS, {n, eqRew}, {});
        }
      }
      Trace("smt-define-fun") << "...rewritten to " << defRew << std::endl;
      d_assertionListDefs.push_back(n);
      d_env.getTopLevelSubstitutions().addSubstitution(
          n[0], defRew, d_defFunRewPf.get());
      return;
    }
  }

  // Ensure that a function definition that is not processed as a substitution
  // above, e.g. a recursive function definition, does not contain free
  // variables. Note that in SyGuS, the body of a definition that is processed
  // as a substitution may refer to variables declared by declare-var, which
  // are bound in the synthesis conjecture where the definition is expanded.
  // Hence, as for assertions, we check the definition after expanding the
  // definitions it uses, since it may refer to such variables through them.
  if (maybeHasFv && isFunDef
      && expr::hasFreeVar(d_env.getTopLevelSubstitutions().apply(n)))
  {
    throw ModalException(
        "Cannot process function definition with free variable.");
  }
}

void Assertions::addDefineFunDefinition(Node n, bool global)
{
  if (global)
  {
    // Global definitions are asserted at check-sat-time because we have to
    // make sure that they are always present
    Assert(!language::isLangSygus(options().base.inputLanguage));
    d_globalDefineFunLemmas.emplace_back(n);
  }
  else
  {
    // We don't permit functions-to-synthesize within recursive function
    // definitions currently. Thus, we should check for free variables if the
    // input language is SyGuS.
    bool maybeHasFv = language::isLangSygus(options().base.inputLanguage);
    addFormula(n, true, maybeHasFv);
  }
}

void Assertions::ensureBoolean(const Node& n)
{
  TypeNode type = n.getType(options().expr.typeChecking);
  if (!type.isBoolean())
  {
    std::stringstream ss;
    ss << "Expected Boolean type\n"
       << "The assertion : " << n << "\n"
       << "Its type      : " << type;
    throw TypeCheckingExceptionPrivate(n, ss.str());
  }
}

}  // namespace smt
}  // namespace cvc5::internal
