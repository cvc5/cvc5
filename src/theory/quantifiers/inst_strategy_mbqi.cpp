/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Model-based quantifier instantiation
 */

#include "theory/quantifiers/inst_strategy_mbqi.h"

#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node_algorithm.h"
#include "expr/sequence.h"
#include "expr/skolem_manager.h"
#include "expr/subs.h"
#include "options/arrays_options.h"
#include "options/datatypes_options.h"
#include "printer/smt2/smt2_printer.h"
#include "smt/set_defaults.h"
#include "theory/arith/arith_utilities.h"
#include "theory/datatypes/theory_datatypes_utils.h"
#include "theory/quantifiers/first_order_model.h"
#include "theory/quantifiers/instantiate.h"
#include "theory/quantifiers/mbqi_enum.h"
#include "theory/quantifiers/preprocess_elim_witness_converter.h"
#include "theory/quantifiers/quantifiers_rewriter.h"
#include "theory/quantifiers/skolemize.h"
#include "theory/quantifiers/term_util.h"
#include "theory/strings/theory_strings_utils.h"
#include "theory/uf/function_const.h"

using namespace std;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace quantifiers {

namespace {

/**
 * Replaces real algebraic numbers by skolems. This is done by converting them
 * to witness terms, which are eliminated by the base class.
 */
class ElimRanNodeConverter : public PreprocessElimWitnessNodeConverter
{
 public:
  ElimRanNodeConverter(Env& env, Valuation& val)
      : PreprocessElimWitnessNodeConverter(env, val)
  {
  }
  Node postConvert(Node n) override
  {
    if (n.getKind() == Kind::REAL_ALGEBRAIC_NUMBER)
    {
      n = arith::mkWitnessForRealAlgebraicNumber(n);
    }
    return PreprocessElimWitnessNodeConverter::postConvert(n);
  }
};

/**
 * Replaces real algebraic numbers by their purification skolems, and collects
 * the constraints that define these skolems. In contrast to the above class,
 * the constraints are quantifier-free, since it is used for subsolver queries,
 * where it is not necessary to justify that the skolems exist.
 */
class PurifyRanNodeConverter : public NodeConverter
{
 public:
  PurifyRanNodeConverter(NodeManager* nm) : NodeConverter(nm) {}
  Node postConvert(Node n) override
  {
    if (n.getKind() != Kind::REAL_ALGEBRAIC_NUMBER)
    {
      return n;
    }
    Node w = arith::mkWitnessForRealAlgebraicNumber(n);
    if (w.getKind() != Kind::WITNESS)
    {
      // the number is rational, w is its value
      return w;
    }
    Node k = d_nm->getSkolemManager()->mkPurifySkolem(n);
    d_constraints.push_back(w[1].substitute(TNode(w[0][0]), TNode(k)));
    return k;
  }
  /** Get the constraints for the skolems introduced by this class */
  const std::vector<Node>& getConstraints() const { return d_constraints; }

 private:
  /** The constraints */
  std::vector<Node> d_constraints;
};

}  // namespace

InstStrategyMbqi::InstStrategyMbqi(Env& env,
                                   QuantifiersState& qs,
                                   QuantifiersInferenceManager& qim,
                                   QuantifiersRegistry& qr,
                                   TermRegistry& tr)
    : QuantifiersModule(env, qs, qim, qr, tr), d_globalSyms(userContext())
{
  // some kinds may appear in model values that cannot be asserted
  // if arraysExp is enabled, we allow STORE_ALL terms in assertions.
  if (!options().arrays.arraysExp)
  {
    d_nonClosedKinds.insert(Kind::STORE_ALL);
  }
  d_nonClosedKinds.insert(Kind::CODATATYPE_BOUND_VARIABLE);
  d_nonClosedKinds.insert(Kind::UNINTERPRETED_SORT_VALUE);
  // may appear in certain models e.g. strings of excessive length
  d_nonClosedKinds.insert(Kind::WITNESS);

  if (d_env.isTheoryProofProducing())
  {
    d_vwpg.reset(new ValidWitnessProofGenerator(env));
  }
  if (options().quantifiers.mbqiEnum)
  {
    d_msenum.reset(new MbqiEnum(env, *this));
  }
  d_subOptions.copyValues(options());
  d_subOptions.write_quantifiers().instMaxRounds = 5;
  smt::SetDefaults::disableChecking(d_subOptions);
}

void InstStrategyMbqi::ppNotifyAssertions(const std::vector<Node>& assertions)
{
  // collecting global symbols from all available assertions
  Skolemize* sk = d_qim.getSkolemize();
  for (const Node& a : assertions)
  {
    std::unordered_set<Node> cur_syms;
    expr::getSymbols(a, cur_syms);
    // Iterate over the symbols in the current assertion
    for (const Node& s : cur_syms)
    {
      // Add the symbol to syms if it's not already present
      d_globalSyms.insert(s);
    }
    if (a.getKind() == Kind::FORALL)
    {
      continue;
    }
    // also consider skolems for (non-top-level) quantified formulas.
    std::unordered_set<Node> qs;
    expr::getSubtermsKind(Kind::FORALL, a, qs, false);
    for (const Node& q : qs)
    {
      std::vector<Node> ks = sk->getSkolemConstants(q);
      for (const Node& s : ks)
      {
        d_globalSyms.insert(s);
      }
    }
  }
}

const context::CDHashSet<Node>& InstStrategyMbqi::getGlobalSyms() const
{
  return d_globalSyms;
}

void InstStrategyMbqi::reset_round(CVC5_UNUSED Theory::Effort e)
{
  d_quantChecked.clear();
}

bool InstStrategyMbqi::needsCheck(Theory::Effort e)
{
  return e >= Theory::EFFORT_LAST_CALL;
}

QuantifiersModule::QEffort InstStrategyMbqi::needsModel(
    CVC5_UNUSED Theory::Effort e)
{
  return QEFFORT_MODEL;
}

void InstStrategyMbqi::check(Theory::Effort e, QEffort quant_e)
{
  if (e != Theory::EFFORT_LAST_CALL || quant_e != QEFFORT_MODEL)
  {
    return;
  }
  beginCallDebug();
  FirstOrderModel* fm = d_treg.getModel();
  if (TraceIsOn("mbqi-model-exp"))
  {
    eq::EqualityEngine* ee = fm->getEqualityEngine();
    Trace("mbqi-model-exp") << "=== InstStrategyMbqi::check" << std::endl;
    Trace("mbqi-model-exp") << "Ground model:" << std::endl;
    Trace("mbqi-model-exp") << ee->debugPrintEqc() << std::endl;
    Trace("mbqi-model-exp") << std::endl;
  }
  // see if the negation of each quantified formula is satisfiable in the model
  std::vector<Node> disj;
  std::vector<TNode> visit;
  for (size_t i = 0, nquant = fm->getNumAssertedQuantifiers(); i < nquant; i++)
  {
    Node q = fm->getAssertedQuantifier(i);
    if (!d_qreg.hasOwnership(q, this))
    {
      continue;
    }
    process(q);
  }
  Trace("mbqi-model-exp") << "=== InstStrategyMbqi::check finished"
                          << std::endl;
  endCallDebug();
}

bool InstStrategyMbqi::checkCompleteFor(Node q)
{
  return d_quantChecked.find(q) != d_quantChecked.end();
}

void InstStrategyMbqi::process(Node q)
{
  Assert(q.getKind() == Kind::FORALL);
  Trace("mbqi-model-exp") << "* Process quantified formula: " << q << std::endl;
  Trace("mbqi") << "Process quantified formula: " << q << std::endl;
  // Cache mapping terms in the skolemized body of q to the form passed to
  // the subsolver. This is local to this call.
  std::unordered_map<Node, Node> tmpConvertMap;
  // list of fresh variables per type
  std::map<TypeNode, std::unordered_set<Node>> freshVarType;
  // model values to the fresh variables
  std::map<Node, Node> mvToFreshVar;

  NodeManager* nm = nodeManager();
  const RepSet* rs = d_treg.getModel()->getRepSet();
  FirstOrderModel* fm = d_treg.getModel();

  // allocate the skolem variables
  Subs skolems;
  for (const Node& v : q[0])
  {
    Node k = mkMbqiSkolem(v);
    skolems.add(v, k);
    // do not take its model value (which does not exist) in conversion below
    tmpConvertMap[k] = k;
  }
  // compute the skolemization in a separate traversal instead of mapping
  // bound variables to skolems. This is to ensure we avoid variable shadowing
  // for model values for functions
  Node skq = skolems.apply(q[1]);
  // convert to query
  Node cbody = convertToQuery(skq, tmpConvertMap, freshVarType);
  Trace("mbqi") << "- converted body: " << cbody << std::endl;

  // check if there are any bad kinds
  if (cbody.isNull())
  {
    Trace("mbqi-model-exp") << "...INTERNAL FAIL" << std::endl;
    Trace("mbqi") << "...failed to convert to query" << std::endl;
    return;
  }
  Assert(!expr::hasSubtermKinds(d_nonClosedKinds, cbody));

  std::vector<Node> constraints;

  // constraint: the negation of the skolemized body
  Node bquery = rewrite(cbody.negate());
  if (!bquery.isConst())
  {
    // if no nested check, don't assert the subquery if it contains quantifiers
    if (options().quantifiers.mbqiNestedCheck
        || !expr::hasSubtermKind(Kind::FORALL, bquery))
    {
      constraints.push_back(bquery);
    }
  }
  else if (!bquery.getConst<bool>())
  {
    d_quantChecked.insert(q);
    Trace("mbqi-model-exp") << "...SUCCESS, by rewriting" << std::endl;
    Trace("mbqi") << "...success, by rewriting" << std::endl;
    return;
  }
  // ensure the entire domain of uninterpreted sorts are converted
  std::unordered_set<TypeNode> processedUsort;
  for (const Node& k : skolems.d_subs)
  {
    TypeNode tn = k.getType();
    if (!tn.isUninterpretedSort()
        || processedUsort.find(tn) != processedUsort.end())
    {
      continue;
    }
    processedUsort.insert(tn);
    // The sort may occur only in the quantifier. Give it a non-empty
    // domain even if evaluating the body did not encounter any values of
    // this sort. This also lets us map the subsolver's value back to a term.
    fm->initializeRepresentativesForType(tn);
    const std::vector<Node>* treps = rs->getTypeRepsOrNull(tn);
    if (treps != nullptr)
    {
      for (const Node& r : *treps)
      {
        Node rv = fm->getValue(r);
        Assert(rv.getKind() == Kind::UNINTERPRETED_SORT_VALUE);
        convertToQuery(rv, tmpConvertMap, freshVarType);
      }
    }
  }
  // constraint: the skolems of the given type are equal to one of the variables
  // introduced for uninterpreted sorts
  std::map<TypeNode, std::unordered_set<Node>>::iterator itk;
  for (const Node& k : skolems.d_subs)
  {
    TypeNode tn = k.getType();
    if (!tn.isUninterpretedSort())
    {
      // not an uninterpreted sort, continue
      continue;
    }
    itk = freshVarType.find(tn);
    if (itk == freshVarType.end() || itk->second.empty())
    {
      Trace("mbqi") << "warning: failed to get vars for type " << tn
                    << std::endl;
      // this should never happen but we explicitly guard for it, since
      // otherwise we would be model unsound below
      DebugUnhandled();
      continue;
    }
    std::vector<Node> disj;
    for (const Node& fv : itk->second)
    {
      disj.push_back(k.eqNode(fv));
    }
    Node instCardCons = nm->mkOr(disj);
    constraints.push_back(instCardCons);
  }

  // constraint: distinctness of variables introduced for uninterpreted
  // constants
  std::vector<Node> allVars;
  for (const std::pair<const TypeNode, std::unordered_set<Node>>& fv :
       freshVarType)
  {
    Assert(!fv.second.empty());
    allVars.insert(allVars.end(), fv.second.begin(), fv.second.end());
    if (fv.second.size() > 1)
    {
      std::vector<Node> fvars(fv.second.begin(), fv.second.end());
      constraints.push_back(nm->mkNode(Kind::DISTINCT, fvars));
    }
  }

  // make the query
  Node query = nm->mkAnd(constraints);
  query = purifyRealAlgebraicNumbers(extendedRewrite(query));

  std::unique_ptr<SolverEngine> mbqiChecker;
  SubsolverSetupInfo ssi(d_env, d_subOptions);
  initializeSubsolver(d_env.getNodeManager(), mbqiChecker, ssi);
  mbqiChecker->setOption("produce-models", "true");
  // set the time limit if applicable
  if (options().quantifiers.mbqiCheckTimeout != 0)
  {
    mbqiChecker->setTimeLimit(options().quantifiers.mbqiCheckTimeout);
  }
  mbqiChecker->assertFormula(query);
  Trace("mbqi") << "*** Check sat..." << std::endl;
  Trace("mbqi") << "  query-o is : " << SkolemManager::getOriginalForm(query)
                << std::endl;
  Trace("mbqi") << "  query is : " << query << std::endl;
  Result r = mbqiChecker->checkSat();
  Trace("mbqi") << "  ...got : " << r << std::endl;
  if (r.getStatus() == Result::UNSAT)
  {
    Trace("mbqi-model-exp") << "...SUCCESS" << std::endl;
    d_quantChecked.insert(q);
    Trace("mbqi") << "...success, SAT" << std::endl;
    return;
  }
  Trace("mbqi-model-exp") << "...FAIL, will instantiate" << std::endl;

  // get the model values for all fresh variables
  for (const Node& v : allVars)
  {
    Node mv = mbqiChecker->getValue(v);
    mvToFreshVar[mv] = v;
    Trace("mbqi-debug") << "mvToFreshVar " << mv << " is " << v << std::endl;
  }

  // get the model values for skolems
  std::vector<Node> vars = skolems.d_subs;
  std::vector<Node> mvs;
  getModelFromSubsolver(*mbqiChecker.get(), vars, mvs);
  if (TraceIsOn("mbqi"))
  {
    Trace("mbqi") << "...model from subsolver is: " << std::endl;
    for (size_t i = 0, nterms = skolems.size(); i < nterms; i++)
    {
      Trace("mbqi") << "  " << skolems.d_subs[i] << " -> " << mvs[i]
                    << std::endl;
    }
  }
  if (options().quantifiers.mbqiEnum)
  {
    std::vector<Node> smvs(mvs);
    std::vector<std::pair<Node, InferenceId>> auxLemmas;
    if (d_msenum->constructInstantiation(
            q, query, vars, smvs, mvToFreshVar, auxLemmas))
    {
      Trace("mbqi-enum") << "Successfully added instantiation." << std::endl;
      for (std::pair<Node, InferenceId>& al : auxLemmas)
      {
        Trace("mbqi-aux-lemma") << "Auxiliary lemma: " << al.second << " : "
                                << al.first << std::endl;
        d_qim.lemma(al.first, al.second);
      }
      return;
    }
    Trace("mbqi-enum")
        << "Failed to add instantiation, revert to normal MBQI..." << std::endl;
  }
  tryInstantiation(q, mvs, InferenceId::QUANTIFIERS_INST_MBQI, mvToFreshVar);
}

bool InstStrategyMbqi::tryInstantiation(
    const Node& q,
    const std::vector<Node>& mvs,
    InferenceId id,
    const std::map<Node, Node>& mvToFreshVar)
{
  std::vector<Node> terms;
  // try to convert those terms to an instantiation
  std::unordered_map<Node, Node> tmpConvertMap;
  for (const Node& v : mvs)
  {
    Node vc = convertFromModel(v, tmpConvertMap, mvToFreshVar);
    if (vc.isNull())
    {
      Trace("mbqi") << "...failed to convert " << v << " from model"
                    << std::endl;
      return false;
    }
    if (expr::hasSubtermKinds(d_nonClosedKinds, vc))
    {
      Trace("mbqi") << "warning: failed to process model value " << vc
                    << ", from " << v
                    << ", use arbitrary term for instantiation" << std::endl;
      vc = NodeManager::mkGroundTerm(v.getType());
      // the arbitrary term may itself contain non-closed kinds, e.g. a
      // constant array when arraysExp is disabled
      if (expr::hasSubtermKinds(d_nonClosedKinds, vc))
      {
        Trace("mbqi") << "...failed to construct arbitrary term " << vc
                      << std::endl;
        return false;
      }
    }
    terms.push_back(vc);
  }

  // get a term that has the same model value as the value each fresh variable
  // in terms represents
  NodeManager* nm = nodeManager();
  SkolemManager* sm = nm->getSkolemManager();
  std::unordered_set<Node> syms;
  for (const Node& v : terms)
  {
    expr::getSymbols(v, syms);
  }
  Subs fvToInst;
  for (const std::pair<const Node, Node>& mvf : mvToFreshVar)
  {
    Node v = mvf.second;
    if (syms.find(v) == syms.end())
    {
      continue;
    }
    // get a term that witnesses this variable
    Node ov = sm->getOriginalForm(v);
    Node mvt = getTermForUSortValue(ov);
    if (mvt.isNull())
    {
      Trace("mbqi") << "warning: failed to get term from value " << ov
                    << ", use arbitrary term in query" << std::endl;
      mvt = NodeManager::mkGroundTerm(ov.getType());
    }
    AssertEqual(v.getType(), mvt.getType());
    fvToInst.add(v, mvt);
  }

  // now convert fresh variables into terms
  for (Node& v : terms)
  {
    v = fvToInst.apply(v);
    // an arbitrary term used above may contain non-closed kinds, e.g. a
    // constant array when arraysExp is disabled. This matters only if the
    // variable it stands for occurs in the instantiation.
    if (expr::hasSubtermKinds(d_nonClosedKinds, v))
    {
      Trace("mbqi") << "...failed to construct term " << v << std::endl;
      return false;
    }
  }

  // Real algebraic numbers cannot appear in instantiations. Similar to witness
  // terms in CEGQI, we replace them by skolems, whose existence is stated in a
  // separate lemma below.
  ElimRanNodeConverter erc(d_env, d_qstate.getValuation());
  for (Node& v : terms)
  {
    if (expr::hasSubtermKind(Kind::REAL_ALGEBRAIC_NUMBER, v))
    {
      v = erc.convert(v);
    }
  }

  // try to add instantiation
  Instantiate* qinst = d_qim.getInstantiate();
  if (!qinst->addInstantiation(q, terms, id))
  {
    // AlwaysAssert(false);
    Trace("mbqi") << "...failed to add instantiation" << std::endl;
    return false;
  }
  for (const Node& ax : erc.getAxioms())
  {
    d_qim.addPendingLemma(ax,
                          InferenceId::QUANTIFIERS_MBQI_WITNESS,
                          LemmaProperty::NONE,
                          d_vwpg.get());
  }
  Trace("mbqi") << "...success, instantiated" << std::endl;
  return true;
}

Node InstStrategyMbqi::getTermForUSortValue(const Node& v)
{
  const RepSet* rs = d_treg.getModel()->getRepSet();
  // Terms that contain cex variables are not legal, in case CEGQI is combined
  // with MBQI.
  Node t = rs->getTermForRepresentative(v);
  if (!t.isNull() && TermUtil::getInstConstAttr(t).isNull())
  {
    return t;
  }
  // Otherwise, do a breadth-first search for v in the values of datatype terms.
  // An entry (d, p, i) is a value d that is the i^th argument of the value at
  // position p in the list. Terms are constructed only for the path to v.
  std::vector<std::tuple<Node, size_t, size_t>> visit;
  std::unordered_set<Node> visited;
  for (const std::pair<const TypeNode, std::vector<Node>>& tr : rs->d_type_reps)
  {
    if (!tr.first.isDatatype())
    {
      continue;
    }
    for (const Node& d : tr.second)
    {
      Node dt = rs->getTermForRepresentative(d);
      if (!dt.isNull() && TermUtil::getInstConstAttr(dt).isNull()
          && visited.insert(d).second)
      {
        visit.emplace_back(d, 0, 0);
      }
    }
  }
  const size_t nroots = visit.size();
  for (size_t i = 0; i < visit.size(); i++)
  {
    Node d = std::get<0>(visit[i]);
    if (d == v)
    {
      // reconstruct the path from the root to v
      std::vector<size_t> path;
      size_t pos = i;
      while (pos >= nroots)
      {
        path.push_back(std::get<2>(visit[pos]));
        pos = std::get<1>(visit[pos]);
      }
      d = std::get<0>(visit[pos]);
      t = rs->getTermForRepresentative(d);
      bool shareSel = options().datatypes.dtSharedSelectors;
      for (auto it = path.rbegin(); it != path.rend(); ++it)
      {
        const DType& dt = d.getType().getDType();
        size_t cindex = datatypes::utils::indexOf(d.getOperator());
        t = datatypes::utils::applySelector(dt[cindex], *it, shareSel, t);
        d = d[*it];
      }
      Trace("mbqi") << "...term for " << v << " is " << t << std::endl;
      return t;
    }
    if (d.getKind() != Kind::APPLY_CONSTRUCTOR)
    {
      continue;
    }
    for (size_t j = 0, nchild = d.getNumChildren(); j < nchild; j++)
    {
      if (visited.insert(d[j]).second)
      {
        visit.emplace_back(d[j], i, j);
      }
    }
  }
  return Node::null();
}

Node InstStrategyMbqi::convertToQuery(
    Node t,
    std::unordered_map<Node, Node>& cmap,
    std::map<TypeNode, std::unordered_set<Node>>& freshVarType)
{
  NodeManager* nm = nodeManager();
  SkolemManager* sm = nm->getSkolemManager();
  FirstOrderModel* fm = d_treg.getModel();
  std::unordered_map<Node, Node>::iterator it;
  std::map<Node, Node> modelValue;
  std::unordered_set<Node> processingChildren;
  std::vector<TNode> visit;
  visit.push_back(t);
  TNode cur;
  do
  {
    cur = visit.back();
    visit.pop_back();
    it = cmap.find(cur);
    Trace("mbqi-debug") << "convertToQuery: " << cur << " " << cur.getKind()
                        << " " << cur.getType() << std::endl;
    if (it != cmap.end())
    {
      // already computed
      continue;
    }
    if (processingChildren.find(cur) == processingChildren.end())
    {
      Kind ck = cur.getKind();
      if (ck == Kind::BOUND_VARIABLE)
      {
        cmap[cur] = cur;
      }
      else if (ck == Kind::CONST_SEQUENCE || ck == Kind::FUNCTION_ARRAY_CONST
               || cur.isVar())
      {
        // constant sequences and variables require two passes
        if (!cur.getType().isFirstClass())
        {
          // can be e.g. tester/constructor/selector
          cmap[cur] = cur;
        }
        else
        {
          std::map<Node, Node>::iterator itm = modelValue.find(cur);
          if (itm == modelValue.end())
          {
            Node mval;
            if (ck == Kind::CONST_SEQUENCE)
            {
              mval = strings::utils::mkConcatForConstSequence(cur);
            }
            else if (ck == Kind::FUNCTION_ARRAY_CONST)
            {
              mval = uf::FunctionConst::toLambda(cur);
            }
            else
            {
              mval = fm->getValue(cur);
            }
            Trace("mbqi-model") << "  M[" << cur << "] = " << mval << "\n";
            modelValue[cur] = mval;
            if (expr::hasSubterm(mval, cur))
            {
              // failed to evaluate in model, keep itself
              cmap[cur] = cur;
            }
            else
            {
              visit.push_back(cur);
              visit.push_back(mval);
            }
          }
          else
          {
            Assert(cmap.find(itm->second) != cmap.end())
                << "Missing " << itm->second;
            cmap[cur] = cmap[itm->second];
          }
        }
      }
      else if (d_nonClosedKinds.find(ck) != d_nonClosedKinds.end())
      {
        // if its a constant, we can continue, we will assume it is distinct
        // from all others of its type
        if (cur.isConst())
        {
          // return the fresh variable for this term
          Node k = sm->mkPurifySkolem(cur);
          freshVarType[cur.getType()].insert(k);
          cmap[cur] = k;
          continue;
        }
        // if this is a bad kind, fail immediately
        return Node::null();
      }
      else if (cur.getNumChildren() == 0)
      {
        cmap[cur] = cur;
      }
      else
      {
        processingChildren.insert(cur);
        visit.push_back(cur);
        if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
        {
          visit.push_back(cur.getOperator());
        }
        visit.insert(visit.end(), cur.begin(), cur.end());
      }
      continue;
    }
    processingChildren.erase(cur);
    bool childChanged = false;
    std::vector<Node> children;
    if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
    {
      children.push_back(cur.getOperator());
    }
    children.insert(children.end(), cur.begin(), cur.end());
    for (Node& cn : children)
    {
      it = cmap.find(cn);
      Assert(it != cmap.end());
      Assert(!it->second.isNull());
      childChanged = childChanged || cn != it->second;
      cn = it->second;
    }
    Node ret = cur;
    if (childChanged)
    {
      ret = rewrite(nm->mkNode(cur.getKind(), children));
    }
    cmap[cur] = ret;
  } while (!visit.empty());

  Assert(cmap.find(cur) != cmap.end());
  return cmap[cur];
}

Node InstStrategyMbqi::convertFromModel(
    Node t,
    std::unordered_map<Node, Node>& cmap,
    const std::map<Node, Node>& mvToFreshVar)
{
  NodeManager* nm = nodeManager();
  std::unordered_map<Node, Node>::iterator it;
  std::map<Node, Node> modelValue;
  std::unordered_set<Node> processingChildren;
  std::vector<TNode> visit;
  visit.push_back(t);
  TNode cur;
  do
  {
    cur = visit.back();
    visit.pop_back();
    it = cmap.find(cur);
    Trace("mbqi-debug") << "convertFromModel: " << cur << " " << cur.getKind()
                        << " " << cur.getType() << std::endl;
    if (it != cmap.end())
    {
      // already computed
      continue;
    }
    if (processingChildren.find(cur) == processingChildren.end())
    {
      Kind ck = cur.getKind();
      if (ck == Kind::UNINTERPRETED_SORT_VALUE)
      {
        // converting from query, find the variable that it is equal to
        std::map<Node, Node>::const_iterator itmv = mvToFreshVar.find(cur);
        if (itmv != mvToFreshVar.end())
        {
          cmap[cur] = itmv->second;
        }
        else
        {
          // Just use the purification skolem if it does not exist. This
          // can happen if our query involved parameteric types (e.g. functions,
          // arrays) over uninterpreted sorts, where their models cannot be
          // statically enforced to be in the finite domain.
          SkolemManager* sm = nm->getSkolemManager();
          cmap[cur] = sm->mkPurifySkolem(cur);
        }
        continue;
      }
      // must convert to concat of sequence units
      // must convert function array constant to lambda
      Node cconv;
      // Note the empty sequence is not converted, since it converts to itself.
      if (ck == Kind::CONST_SEQUENCE && !cur.getConst<Sequence>().empty())
      {
        cconv = strings::utils::mkConcatForConstSequence(cur);
      }
      else if (ck == Kind::FUNCTION_ARRAY_CONST)
      {
        cconv = uf::FunctionConst::toLambda(cur);
      }
      if (!cconv.isNull())
      {
        Node cconvRet = convertFromModel(cconv, cmap, mvToFreshVar);
        if (cconvRet.isNull())
        {
          return cconvRet;
        }
        cmap[cur] = cconvRet;
        continue;
      }
      else if (cur.getNumChildren() == 0)
      {
        cmap[cur] = cur;
        continue;
      }
      processingChildren.insert(cur);
      visit.push_back(cur);
      if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
      {
        visit.push_back(cur.getOperator());
      }
      visit.insert(visit.end(), cur.begin(), cur.end());
      continue;
    }
    processingChildren.erase(cur);
    bool childChanged = false;
    std::vector<Node> children;
    if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
    {
      children.push_back(cur.getOperator());
    }
    children.insert(children.end(), cur.begin(), cur.end());
    for (Node& cn : children)
    {
      it = cmap.find(cn);
      Assert(it != cmap.end());
      Assert(!it->second.isNull());
      childChanged = childChanged || cn != it->second;
      cn = it->second;
    }
    Node ret = cur;
    if (childChanged)
    {
      ret = rewrite(nm->mkNode(cur.getKind(), children));
    }
    cmap[cur] = ret;
  } while (!visit.empty());

  Assert(cmap.find(cur) != cmap.end());
  return cmap[cur];
}

Node InstStrategyMbqi::mkMbqiSkolem(const Node& t)
{
  SkolemManager* skm = nodeManager()->getSkolemManager();
  return skm->mkInternalSkolemFunction(
      InternalSkolemId::MBQI_INPUT, t.getType(), {t});
}

Node InstStrategyMbqi::purifyRealAlgebraicNumbers(const Node& query)
{
  if (!expr::hasSubtermKind(Kind::REAL_ALGEBRAIC_NUMBER, query))
  {
    return query;
  }
  NodeManager* nm = nodeManager();
  PurifyRanNodeConverter prc(nm);
  std::vector<Node> conj{prc.convert(query)};
  const std::vector<Node>& cs = prc.getConstraints();
  conj.insert(conj.end(), cs.begin(), cs.end());
  return nm->mkAnd(conj);
}

Result InstStrategyMbqi::checkWithSubsolverSimple(
    Node query, const SubsolverSetupInfo& info)
{
  query = purifyRealAlgebraicNumbers(extendedRewrite(query));
  if (!options().quantifiers.mbqiNestedCheck
      && expr::hasSubtermKind(Kind::FORALL, query))
  {
    Trace("mbqi") << "*** SKIP " << query << std::endl;
    return Result();
  }
  return checkWithSubsolver(query,
                            info,
                            options().quantifiers.mbqiCheckTimeout != 0,
                            options().quantifiers.mbqiCheckTimeout);
}

}  // namespace quantifiers
}  // namespace theory
}  // namespace cvc5::internal
