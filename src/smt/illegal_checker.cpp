/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Utility for checking for illegal inputs
 */

#include "smt/illegal_checker.h"

#include <unordered_set>

#include "base/modal_exception.h"
#include "expr/dtype.h"
#include "expr/node_algorithm.h"
#include "options/arith_options.h"
#include "options/arrays_options.h"
#include "options/bags_options.h"
#include "options/base_options.h"
#include "options/datatypes_options.h"
#include "options/ff_options.h"
#include "options/fp_options.h"
#include "options/main_options.h"
#include "options/sep_options.h"
#include "options/sets_options.h"
#include "options/smt_options.h"
#include "options/uf_options.h"
#include "smt/env.h"
#include "smt/logic_exception.h"
#include "theory/bags/bags_utils.h"
#include "theory/trust_substitutions.h"

namespace cvc5::internal {
namespace smt {

IllegalChecker::IllegalChecker(Env& e, bool isInternalSubsolver)
    : EnvObj(e),
      d_visited(userContext()),
      d_visitedFun(userContext()),
      d_assertionIndex(userContext(), 0),
      d_checkFolds(false),
      d_checkedFolds(userContext())
{
  // Determine any illegal kinds that are dependent on options that need to be
  // guarded here. Note that nearly all illegal kinds should be properly guarded
  // by either the theory engine, theory solvers, or by theory rewriters. We
  // only require special handling for rare cases, including array constants,
  // where array constants *must* be rewritten by the rewriter for the purposes
  // of model verification, but we do not want array constants to appear in
  // assertions unless --arrays-exp is enabled.

  // Note that we don't guard against HO_APPLY, since it can naturally be
  // handled in proofs.

  // Array constants are not supported unless arraysExp is enabled
  if (logicInfo().isTheoryEnabled(theory::THEORY_ARRAYS)
      && !options().arrays.arraysExp)
  {
    d_illegalKinds.insert(Kind::STORE_ALL);
  }
  if (logicInfo().isTheoryEnabled(theory::THEORY_ARITH)
      && !options().arith.arithExp)
  {
    d_illegalKinds.insert(Kind::POW);
    d_illegalKinds.insert(Kind::PI);
    d_illegalKinds.insert(Kind::EXPONENTIAL);
    d_illegalKinds.insert(Kind::SINE);
    d_illegalKinds.insert(Kind::COSINE);
    d_illegalKinds.insert(Kind::TANGENT);
    d_illegalKinds.insert(Kind::COSECANT);
    d_illegalKinds.insert(Kind::SECANT);
    d_illegalKinds.insert(Kind::COTANGENT);
    d_illegalKinds.insert(Kind::ARCSINE);
    d_illegalKinds.insert(Kind::ARCCOSINE);
    d_illegalKinds.insert(Kind::ARCTANGENT);
    d_illegalKinds.insert(Kind::ARCCOSECANT);
    d_illegalKinds.insert(Kind::ARCSECANT);
    d_illegalKinds.insert(Kind::ARCCOTANGENT);
    d_illegalKinds.insert(Kind::SQRT);
    d_illegalKinds.insert(Kind::IAND);
    d_illegalKinds.insert(Kind::PIAND);
    d_illegalKinds.insert(Kind::POW2);
    d_illegalKinds.insert(Kind::INTS_LOG2);
  }
  if (logicInfo().isTheoryEnabled(theory::THEORY_DATATYPES)
      && !options().datatypes.datatypesExp)
  {
    d_illegalKinds.insert(Kind::MATCH);
    // catches all occurrences of nullables
    d_illegalKinds.insert(Kind::NULLABLE_TYPE);
    // tuple projections are eliminated by the rewriter via the rule
    // ProofRewriteRule::DT_TUPLE_PROJECT_ELIM, which is only supported in the
    // expert signature
    d_illegalKinds.insert(Kind::TUPLE_PROJECT);
  }
  if (logicInfo().hasCardinalityConstraints() && !options().uf.ufCardExp)
  {
    d_illegalKinds.insert(Kind::CARDINALITY_CONSTRAINT);
  }
  if (logicInfo().isTheoryEnabled(theory::THEORY_SETS))
  {
    if (!options().sets.setsCardExp)
    {
      d_illegalKinds.insert(Kind::SET_CARD);
    }
    // Extended set operators are not supported unless setsExp is enabled. We
    // guard against them here in restricted modes since the check in the
    // theory solver is not applied if they are eliminated by rewriting
    // beforehand, e.g. set complement is rewritten to a set difference with
    // the universe set, which is a trusted step.
    if (!options().sets.setsExp
        && options().base.safeMode != options::SafeMode::UNRESTRICTED)
    {
      d_illegalKinds.insert(Kind::SET_COMPLEMENT);
      d_illegalKinds.insert(Kind::SET_UNIVERSE);
    }
    if (!options().sets.relsExp)
    {
      d_illegalKinds.insert(Kind::RELATION_TABLE_JOIN);
      d_illegalKinds.insert(Kind::RELATION_TRANSPOSE);
      d_illegalKinds.insert(Kind::RELATION_PRODUCT);
      d_illegalKinds.insert(Kind::RELATION_JOIN);
      d_illegalKinds.insert(Kind::RELATION_TCLOSURE);
      d_illegalKinds.insert(Kind::RELATION_IDEN);
      d_illegalKinds.insert(Kind::RELATION_JOIN_IMAGE);
      d_illegalKinds.insert(Kind::RELATION_GROUP);
      d_illegalKinds.insert(Kind::RELATION_AGGREGATE);
      d_illegalKinds.insert(Kind::RELATION_PROJECT);
    }
    // Operators taking function arguments require higher-order logic, which
    // is not available unless ufHoExp is enabled. We guard against them here
    // since the check in the theory solver is not applied if they are
    // eliminated by rewriting beforehand, e.g. (set.map f S) where f is a
    // defined function is rewritten using lambda elimination.
    if (!options().uf.ufHoExp)
    {
      d_illegalKinds.insert(Kind::SET_MAP);
      d_illegalKinds.insert(Kind::SET_FILTER);
      d_illegalKinds.insert(Kind::SET_ALL);
      d_illegalKinds.insert(Kind::SET_SOME);
      d_illegalKinds.insert(Kind::SET_FOLD);
    }
  }
  // unsupported theories disables all kinds belonging to the theory
  std::unordered_set<theory::TheoryId> unsupportedTheories;
  if (logicInfo().isTheoryEnabled(theory::THEORY_FP) && !options().fp.fp)
  {
    unsupportedTheories.insert(theory::TheoryId::THEORY_FP);
    // Require a special check for rounding mode
    d_illegalTypes.insert(nodeManager()->roundingModeType());
  }
  if (logicInfo().isTheoryEnabled(theory::THEORY_FF) && !options().ff.ff)
  {
    unsupportedTheories.insert(theory::TheoryId::THEORY_FF);
  }
  if (logicInfo().isTheoryEnabled(theory::THEORY_BAGS) && !options().bags.bags)
  {
    unsupportedTheories.insert(theory::TheoryId::THEORY_BAGS);
  }
  if (logicInfo().isTheoryEnabled(theory::THEORY_SEP) && !options().sep.sep)
  {
    unsupportedTheories.insert(theory::TheoryId::THEORY_SEP);
  }
  if (!unsupportedTheories.empty())
  {
    for (int32_t i = 0; i < static_cast<int32_t>(Kind::LAST_KIND); ++i)
    {
      Kind k = static_cast<Kind>(i);
      // these two kinds are special cased in kindToTheoryId, skip
      if (k == Kind::UNDEFINED_KIND || k == Kind::NULL_EXPR)
      {
        continue;
      }
      theory::TheoryId tid = theory::kindToTheoryId(k);
      if (unsupportedTheories.find(tid) != unsupportedTheories.end())
      {
        d_illegalKinds.insert(k);
      }
    }
  }
  // bag.fold, set.fold, table.aggr and rel.aggr combine the elements in an
  // unspecified order, so their function must not depend on it. This is
  // checked here, before the assertions are rewritten, since rewriting may
  // evaluate a fold in some order of its elements.
  d_checkFolds = !isInternalSubsolver
                 && (logicInfo().isTheoryEnabled(theory::THEORY_BAGS)
                     || logicInfo().isTheoryEnabled(theory::THEORY_SETS));
}

void IllegalChecker::checkAssertions(Assertions& as)
{
  // if not higher-order, we also check for function terms
  bool isHol = logicInfo().isHigherOrder();
  if (isHol && d_illegalKinds.empty() && d_illegalTypes.empty()
      && !d_checkFolds)
  {
    // nothing to check
    return;
  }
  // check illegal kinds here
  const context::CDList<Node>& assertions = as.getAssertionList();
  size_t asize = assertions.size();
  bool checkKinds =
      !d_illegalKinds.empty() || !d_illegalTypes.empty() || d_checkFolds;
  // the function definitions, computed lazily
  std::unordered_set<Node> defs;
  for (size_t i = d_assertionIndex.get(); i < asize; ++i)
  {
    Node n = assertions[i];
    Trace("illegal-check") << "Check assertion " << n << std::endl;
    Kind k = checkKinds ? checkInternal(n) : Kind::UNDEFINED_KIND;
    if (k != Kind::UNDEFINED_KIND)
    {
      std::stringstream ss;
      ss << "Cannot handle assertion with term of kind " << k
         << " in this configuration.";
      // suggested options only in non-safe builds
#if !defined(CVC5_SAFE_MODE) && !defined(CVC5_STABLE_MODE)
      if (k == Kind::STORE_ALL)
      {
        ss << " Try --arrays-exp.";
      }
      else
      {
        theory::TheoryId tid = theory::kindToTheoryId(k);
        // if the kind was disabled based a theory, report it.
        switch (tid)
        {
          case theory::THEORY_FF: ss << " Try --ff."; break;
          case theory::THEORY_FP: ss << " Try --fp."; break;
          case theory::THEORY_BAGS: ss << " Try --bags."; break;
          case theory::THEORY_SEP: ss << " Try --sep."; break;
          default: break;
        }
      }
#endif
      throw SafeLogicException(ss.str());
    }
    if (isHol)
    {
      continue;
    }
    // Function definitions are equalities (= f (lambda x t)), where only t is
    // required to not have function terms.
    if (n.getKind() == Kind::EQUAL && n[1].getKind() == Kind::LAMBDA)
    {
      if (defs.empty())
      {
        defs = as.getCurrentAssertionListDefitions();
      }
      if (defs.find(n) != defs.end())
      {
        n = n[1][1];
      }
    }
    checkFunctionTerms(n);
  }
  d_assertionIndex = asize;
}

void IllegalChecker::checkFunctionTerms(TNode n)
{
  theory::TrustSubstitutionMap& tsm = d_env.getTopLevelSubstitutions();
  std::vector<TNode> visit{n};
  do
  {
    TNode cur = visit.back();
    visit.pop_back();
    if (d_visitedFun.find(cur) != d_visitedFun.end())
    {
      continue;
    }
    d_visitedFun.insert(cur);
    // the operator of an application may be a function, but not its arguments
    if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
    {
      TNode op = cur.getOperator();
      visit.insert(visit.end(), op.begin(), op.end());
    }
    for (TNode cc : cur)
    {
      // Bound variables are skipped, since synthesis conjectures may quantify
      // over functions and pass them as arguments, e.g. for abduction.
      // Equalities between functions are used when checking synthesis
      // solutions, and are permitted if they do not involve defined functions.
      if (cc.getKind() != Kind::BOUND_VARIABLE && cc.getType().isFunction()
          && (cur.getKind() != Kind::EQUAL
              || (cc.isVar() && tsm.get().hasSubstitution(cc))))
      {
        throw LogicException(
            "Function terms are only supported with higher-order logic. Try "
            "adding the logic prefix HO_.");
      }
      visit.push_back(cc);
    }
  } while (!visit.empty());
}

Kind IllegalChecker::checkInternal(TNode n)
{
  std::vector<TNode> visit;
  std::unordered_set<TypeNode> allTypes;
  TNode cur;
  visit.push_back(n);
  Kind k;
  do
  {
    cur = visit.back();
    visit.pop_back();
    if (d_visited.find(cur) == d_visited.end())
    {
      k = cur.getKind();
      if (d_illegalKinds.find(k) != d_illegalKinds.end())
      {
        return k;
      }
      else if (d_checkFolds
               && (k == Kind::BAG_FOLD || k == Kind::SET_FOLD
                   || k == Kind::TABLE_AGGREGATE
                   || k == Kind::RELATION_AGGREGATE))
      {
        checkFold(cur);
      }
      else if (cur.isVar())
      {
        // check its type
        TypeNode tn = cur.getType();
        expr::getComponentTypes(tn, allTypes);
      }
      d_visited.insert(cur);
      if (cur.hasOperator())
      {
        visit.push_back(cur.getOperator());
      }
      visit.insert(visit.end(), cur.begin(), cur.end());
    }
  } while (!visit.empty());
  // now, go back and check if the types are legal
  std::vector<TypeNode> tlist(allTypes.begin(), allTypes.end());
  for (size_t i = 0; i < tlist.size(); i++)
  {
    TypeNode tn = tlist[i];
    // Must additionally get the subfield types from datatypes.
    if (tn.isDatatype())
    {
      const DType& dt = tn.getDType();
      std::unordered_set<TypeNode> sftypes = dt.getSubfieldTypes();
      std::unordered_set<TypeNode> sfctypes;
      // get the component types of each of the subfield types
      for (const TypeNode& sft : sftypes)
      {
        // as an optimization, if we've already considered this type, don't
        // have to find its component types
        if (allTypes.find(sft) == allTypes.end())
        {
          expr::getComponentTypes(sft, sfctypes);
        }
      }
      for (const TypeNode& sft : sfctypes)
      {
        if (allTypes.find(sft) == allTypes.end())
        {
          tlist.emplace_back(sft);
          allTypes.insert(sft);
        }
      }
    }
    k = tn.getKind();
    if (d_illegalKinds.find(k) != d_illegalKinds.end()
        || d_illegalTypes.find(tn) != d_illegalTypes.end())
    {
      std::stringstream ss;
      ss << "Cannot handle term with type " << tn << " in this configuration";
      throw SafeLogicException(ss.str());
    }
  }
  return Kind::UNDEFINED_KIND;
}

void IllegalChecker::checkFold(TNode fold)
{
  // The function f is checked once, or once for each operator of an
  // aggregate, which has the grouped columns.
  Node key = fold[0];
  if (fold.getMetaKind() == kind::metakind::PARAMETERIZED)
  {
    key = nodeManager()->mkNode(Kind::SEXPR, fold.getOperator(), key);
  }
  if (d_checkedFolds.find(key) == d_checkedFolds.end())
  {
    theory::bags::BagsUtils::checkOrderIndependence(d_env, fold);
    d_checkedFolds.insert(key);
  }
}

}  // namespace smt
}  // namespace cvc5::internal
