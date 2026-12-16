/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Solver for the theory of bags.
 */

#include "theory/bags/bag_solver.h"

#include "expr/emptybag.h"
#include "expr/node_algorithm.h"
#include "options/bags_options.h"
#include "theory/bags/bags_utils.h"
#include "theory/bags/fold_solver.h"
#include "theory/bags/inference_generator.h"
#include "theory/bags/inference_manager.h"
#include "theory/bags/solver_state.h"
#include "theory/bags/term_registry.h"
#include "theory/theory_model.h"
#include "theory/uf/equality_engine_iterator.h"
#include "util/rational.h"

using namespace std;
using namespace cvc5::context;
using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace bags {

BagSolver::BagSolver(Env& env,
                     SolverState& s,
                     InferenceManager& im,
                     FoldSolver& fold)
    : EnvObj(env),
      d_state(s),
      d_ig(env, &s, &im),
      d_im(im),
      d_fold(fold),
      d_mapCache(userContext()),
      d_singleOccurrence(userContext()),
      d_forcedMapElements(userContext()),
      d_mapUpImages(userContext()),
      d_forcedMapUp(userContext()),
      d_fullMaps(userContext()),
      d_restrictedMaps(false),
      d_mapMismatch(false)
{
  d_zero = nodeManager()->mkConstInt(Rational(0));
  d_one = nodeManager()->mkConstInt(Rational(1));
  d_true = nodeManager()->mkConst(true);
  d_false = nodeManager()->mkConst(false);
  if (options().bags.bagsFoldSolver)
  {
    d_ig.setFoldSolver(&fold);
  }
}

BagSolver::~BagSolver() {}

void BagSolver::checkBasicOperations()
{
  checkDisequalBagTerms();

  // At this point, all bag and count representatives should be in the solver
  // state.
  for (const Node& bag : d_state.getBags())
  {
    if (!isRepresentative(bag))
    {
      continue;
    }
    // iterate through all bags terms in each equivalent class
    eq::EqClassIterator it =
        eq::EqClassIterator(bag, d_state.getEqualityEngine());
    while (!it.isFinished())
    {
      Node n = (*it);
      Kind k = n.getKind();
      switch (k)
      {
        case Kind::BAG_EMPTY: checkEmpty(n); break;
        case Kind::BAG_MAKE: checkBagMake(n); break;
        case Kind::BAG_UNION_DISJOINT: checkUnionDisjoint(n); break;
        case Kind::BAG_UNION_MAX: checkUnionMax(n); break;
        case Kind::BAG_INTER_MIN: checkIntersectionMin(n); break;
        case Kind::BAG_DIFFERENCE_SUBTRACT: checkDifferenceSubtract(n); break;
        case Kind::BAG_DIFFERENCE_REMOVE: checkDifferenceRemove(n); break;
        case Kind::BAG_SETOF: checkSetof(n); break;
        case Kind::BAG_FILTER: checkFilter(n); break;
        case Kind::TABLE_PRODUCT: checkProduct(n); break;
        case Kind::TABLE_JOIN: checkJoin(n); break;
        case Kind::TABLE_GROUP: checkGroup(n); break;
        default: break;
      }
      it++;
    }
  }

  // add non negative constraints for all multiplicities
  for (const Node& n : d_state.getBags())
  {
    for (const Node& e : d_state.getElements(n))
    {
      checkNonNegativeCountTerms(n, d_state.getRepresentative(e));
    }
  }
}

void BagSolver::checkQuantifiedOperations()
{
  for (const Node& bag : d_state.getBags())
  {
    if (!isRepresentative(bag))
    {
      continue;
    }
    // iterate through all bags terms in each equivalent class
    eq::EqClassIterator it =
        eq::EqClassIterator(bag, d_state.getEqualityEngine());
    while (!it.isFinished())
    {
      Node n = (*it);
      Kind k = n.getKind();
      switch (k)
      {
        case Kind::BAG_MAP: checkMap(n); break;
        default: break;
      }
      it++;
    }
  }

  // add non negative constraints for all multiplicities
  for (const Node& n : d_state.getBags())
  {
    for (const Node& e : d_state.getElements(n))
    {
      checkNonNegativeCountTerms(n, d_state.getRepresentative(e));
    }
  }
}

void BagSolver::checkFold() { d_fold.checkFull(); }

void BagSolver::reset()
{
  d_skippedMapElements.clear();
  d_skippedMapUp.clear();
  d_restrictedMaps = false;
}

bool BagSolver::needsCheckLastEffort() const
{
  return !d_skippedMapElements.empty() || !d_skippedMapUp.empty()
         || d_restrictedMaps;
}

bool BagSolver::hasMapMismatch() const { return d_mapMismatch; }

bool BagSolver::mapAgreesWithModel(TheoryModel* m, const Node& n)
{
  if (expr::hasSubtermKinds({Kind::BAG_FOLD,
                             Kind::BAG_CARD,
                             Kind::BAG_COUNT,
                             Kind::BAG_MAP,
                             Kind::BAG_FILTER,
                             Kind::TABLE_AGGREGATE,
                             Kind::TABLE_GROUP},
                            n[0]))
  {
    // The function computes with bags, as the function that table.aggr is
    // reduced to does: the fold solver gives its folds their values.
    return true;
  }
  Node a = m->getValue(n[1]);
  // The value of the class of n, which the model gives n. getValue(n) would
  // evaluate the map on the value of its argument, which agrees with the
  // argument by construction.
  Node value = m->getRepresentative(n);
  if (!a.isConst() || !value.isConst())
  {
    return true;
  }
  std::map<Node, Rational> expected;
  for (const std::pair<const Node, Rational>& p : BagsUtils::getBagElements(a))
  {
    Node image = m->getValue(d_ig.mkApplyFunction(n[0], p.first));
    if (!image.isConst())
    {
      return true;
    }
    expected[image] += p.second;
  }
  return expected == BagsUtils::getBagElements(value);
}

void BagSolver::checkLastCall(TheoryModel* m)
{
  NodeManager* nm = nodeManager();
  for (const std::pair<Node, Node>& p : d_skippedMapUp)
  {
    const Node& n = p.first;
    const Node& x = p.second;
    // x occurs in A: its image must occur in the map
    Node inA = m->getValue(nm->mkNode(Kind::BAG_COUNT, x, n[1]));
    if (!inA.isConst() || inA.getConst<Rational>().sgn() <= 0)
    {
      continue;
    }
    Node fx = d_ig.mkApplyFunction(n[0], x);
    Node inMap = m->getValue(nm->mkNode(Kind::BAG_COUNT, fx, n));
    if (inMap.isConst() && inMap.getConst<Rational>().sgn() > 0)
    {
      continue;
    }
    Trace("bags-map-members") << "BagSolver: the image of " << x
                              << " does not occur in " << n << std::endl;
    d_forcedMapUp.insert(nm->mkNode(Kind::SEXPR, n, x));
    InferInfo up = d_state.isInjective(n[0]) ? d_ig.mapUpInjective(n, x)
                                             : d_ig.mapUp1(n, x);
    d_im.lemmaTheoryInference(&up);
  }
  for (const std::pair<Node, Node>& p : d_skippedMapElements)
  {
    const Node& n = p.first;
    const Node& y = p.second;
    Node yv = m->getValue(y);
    // does an element that occurs in A map to y in the model?
    bool mapped = false;
    Node bag = d_state.getRepresentative(n[1]);
    for (const std::pair<Node, Node>& ec : d_state.getElementCountPairs(bag))
    {
      Node cv = m->getValue(ec.second);
      if (!cv.isConst() || cv.getConst<Rational>().sgn() <= 0)
      {
        continue;
      }
      Node fx = d_ig.mkApplyFunction(n[0], ec.first);
      if (m->getValue(fx) == yv)
      {
        mapped = true;
        break;
      }
    }
    if (!mapped)
    {
      continue;
    }
    Trace("bags-map-members")
        << "BagSolver: an element of " << n[1] << " maps to " << y
        << ", which does not occur in the map" << std::endl;
    d_forcedMapElements.insert(nm->mkNode(Kind::SEXPR, n, y));
    if (d_state.isInjective(n[0]))
    {
      InferInfo down = d_ig.mapDownInjective(n, y);
      d_im.lemmaTheoryInference(&down);
    }
    else
    {
      InferInfo count = d_ig.mapCount(n, y, d_fold.mkMapCount(n, y));
      d_im.lemmaTheoryInference(&count);
    }
  }
  d_mapMismatch = false;
  if (d_im.hasPendingLemma() || !options().bags.bagsFoldSolver
      || !options().bags.bagsMapMembers)
  {
    return;
  }
  // The rules above look only at the terms that were skipped. A map can still
  // have a wrong value in the model, for an element whose image has no term.
  // Two bags that are disequal can also get one value in the model, when two
  // of their elements get one value. Then the rules of every map apply in
  // full.
  bool disequal = true;
  for (const auto& p : d_state.getDisequalBagTerms())
  {
    Node v0 = m->getValue(p.first[0]);
    Node v1 = m->getValue(p.first[1]);
    if (v0 == v1)
    {
      Trace("bags-map-members") << "BagSolver: " << p.first[0] << " and "
                                << p.first[1] << " have one value" << std::endl;
      disequal = false;
      break;
    }
  }
  std::vector<Node> wrong;
  for (const Node& bag : d_state.getBags())
  {
    eq::EqClassIterator it =
        eq::EqClassIterator(bag, d_state.getEqualityEngine());
    for (; !it.isFinished(); ++it)
    {
      Node n = *it;
      if (n.getKind() == Kind::BAG_MAP && !d_fullMaps.contains(n)
          && (!disequal || !mapAgreesWithModel(m, n)))
      {
        wrong.push_back(n);
      }
    }
  }
  if (!disequal)
  {
    d_mapMismatch = true;
  }
  for (const Node& n : wrong)
  {
    Trace("bags-map-members") << "BagSolver: the value of " << n
                              << " is wrong in the model" << std::endl;
    d_fullMaps.insert(n);
    d_mapMismatch = true;
    checkMap(n);
  }
}

bool BagSolver::isRepresentative(const Node& bag) const
{
  return d_state.getRepresentative(bag) == bag;
}

set<Node> BagSolver::getElementsForBinaryOperator(const Node& n)
{
  set<Node> elements;
  const set<Node>& downwards = d_state.getElements(n);
  const set<Node>& upwards0 = d_state.getElements(n[0]);
  const set<Node>& upwards1 = d_state.getElements(n[1]);

  set_union(downwards.begin(),
            downwards.end(),
            upwards0.begin(),
            upwards0.end(),
            inserter(elements, elements.begin()));
  elements.insert(upwards1.begin(), upwards1.end());
  return elements;
}

void BagSolver::checkEmpty(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_EMPTY);
  for (const Node& e : d_state.getElements(n))
  {
    InferInfo i = d_ig.empty(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkUnionDisjoint(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_UNION_DISJOINT);
  std::set<Node> elements = getElementsForBinaryOperator(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.unionDisjoint(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkUnionMax(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_UNION_MAX);
  std::set<Node> elements = getElementsForBinaryOperator(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.unionMax(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkIntersectionMin(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_INTER_MIN);
  std::set<Node> elements = getElementsForBinaryOperator(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.intersection(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkDifferenceSubtract(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_DIFFERENCE_SUBTRACT);
  std::set<Node> elements = getElementsForBinaryOperator(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.differenceSubtract(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

bool BagSolver::checkBagMake()
{
  bool sentLemma = false;
  for (const Node& bag : d_state.getBags())
  {
    if (!isRepresentative(bag))
    {
      continue;
    }
    TypeNode bagType = bag.getType();
    NodeManager* nm = nodeManager();
    Node empty = nm->mkConst(EmptyBag(bagType));
    if (d_state.areEqual(empty, bag) || d_state.areDisequal(empty, bag))
    {
      continue;
    }

    // look for BAG_MAKE terms in the equivalent class
    eq::EqClassIterator it =
        eq::EqClassIterator(bag, d_state.getEqualityEngine());
    while (!it.isFinished())
    {
      Node n = (*it);
      if (n.getKind() == Kind::BAG_MAKE)
      {
        Trace("bags-check") << "splitting on node " << std::endl;
        InferInfo i = d_ig.bagMake(n);
        sentLemma |= d_im.lemmaTheoryInference(&i);
        // it is enough to split only once per equivalent class
        break;
      }
      it++;
    }
  }
  return sentLemma;
}

void BagSolver::checkBagMake(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_MAKE);
  Trace("bags::BagSolver::postCheck")
      << "BagSolver::checkBagMake Elements of " << n
      << " are: " << d_state.getElements(n) << std::endl;
  for (const Node& e : d_state.getElements(n))
  {
    InferInfo i = d_ig.bagMake(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}
void BagSolver::checkNonNegativeCountTerms(const Node& bag, const Node& element)
{
  InferInfo i = d_ig.nonNegativeCount(bag, element);
  d_im.lemmaTheoryInference(&i);
}

void BagSolver::checkDifferenceRemove(const Node& n)
{
  Assert(n.getKind() == Kind::BAG_DIFFERENCE_REMOVE);
  std::set<Node> elements = getElementsForBinaryOperator(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.differenceRemove(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkSetof(Node n)
{
  Assert(n.getKind() == Kind::BAG_SETOF);
  set<Node> elements;
  const set<Node>& downwards = d_state.getElements(n);
  const set<Node>& upwards = d_state.getElements(n[0]);

  elements.insert(downwards.begin(), downwards.end());
  elements.insert(upwards.begin(), upwards.end());

  for (const Node& e : elements)
  {
    InferInfo i = d_ig.setof(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkDisequalBagTerms()
{
  for (const auto& [equality, witness] : d_state.getDisequalBagTerms())
  {
    InferInfo info = d_ig.bagDisequality(equality, witness);
    d_im.lemmaTheoryInference(&info);
  }
}

bool BagSolver::isMember(const Node& e, const Node& bag)
{
  NodeManager* nm = nodeManager();
  Node count = nm->mkNode(Kind::BAG_COUNT, e, bag);
  Node member = rewrite(nm->mkNode(Kind::GEQ, count, d_one));
  if (member.isConst())
  {
    return member.getConst<bool>();
  }
  bool value = false;
  if (d_state.getValuation().hasSatValue(member, value))
  {
    return value;
  }
  // not decided: first try with e not in the bag
  Node split = nm->mkNode(Kind::OR, member, member.notNode());
  if (d_im.lemma(split, InferenceId::BAGS_MAP_MEMBER))
  {
    d_im.preferPhase(member, false);
  }
  return false;
}

bool BagSolver::usesMapUpElement(const Node& n, const Node& x)
{
  NodeManager* nm = nodeManager();
  if (!d_forcedMapUp.contains(nm->mkNode(Kind::SEXPR, n, x)))
  {
    // is a term of the class of x an image under n?
    eq::EqualityEngine* ee = d_state.getEqualityEngine();
    bool isImage = false;
    if (ee->hasTerm(x))
    {
      eq::EqClassIterator it =
          eq::EqClassIterator(ee->getRepresentative(x), ee);
      while (!it.isFinished() && !isImage)
      {
        isImage = d_mapUpImages.contains(nm->mkNode(Kind::SEXPR, n, *it));
        ++it;
      }
    }
    else
    {
      isImage = d_mapUpImages.contains(nm->mkNode(Kind::SEXPR, n, x));
    }
    if (isImage)
    {
      d_skippedMapUp.emplace_back(n, x);
      return false;
    }
  }
  // The image, and the term that preprocessing puts in its place in a lemma:
  // (div x 2) becomes a skolem there, which is the term the equality engine
  // has.
  Node fx = d_ig.mkApplyFunction(n[0], x);
  d_mapUpImages.insert(nm->mkNode(Kind::SEXPR, n, fx));
  Node pfx = d_state.getValuation().getPreprocessedTerm(fx);
  if (pfx != fx)
  {
    d_mapUpImages.insert(nm->mkNode(Kind::SEXPR, n, pfx));
  }
  return true;
}

bool BagSolver::usesMapElement(const Node& n,
                               const Node& mapSkolem,
                               const Node& y)
{
  if (isMember(y, mapSkolem)
      || d_forcedMapElements.contains(nodeManager()->mkNode(Kind::SEXPR, n, y)))
  {
    return true;
  }
  d_skippedMapElements.emplace_back(n, y);
  return false;
}

void BagSolver::checkMap(Node n)
{
  Assert(n.getKind() == Kind::BAG_MAP);
  const set<Node>& downwards = d_state.getElements(n);
  const set<Node>& upwards = d_state.getElements(n[1]);
  // with the fold solver, only the terms that occur in the bags are used
  bool members = options().bags.bagsFoldSolver && options().bags.bagsMapMembers
                 && !d_fullMaps.contains(n);
  d_restrictedMaps = d_restrictedMaps || members;
  Node mapSkolem;
  if (members)
  {
    mapSkolem = d_ig.getMapSkolem(n);
  }
  if (d_state.isInjective(n[0]))
  {
    for (const Node& z : downwards)
    {
      if (members && !usesMapElement(n, mapSkolem, z))
      {
        continue;
      }
      InferInfo upInference = d_ig.mapDownInjective(n, z);
      d_im.lemmaTheoryInference(&upInference);
    }
    for (const Node& x : upwards)
    {
      if (members && (!isMember(x, n[1]) || !usesMapUpElement(n, x)))
      {
        continue;
      }
      InferInfo upInference = d_ig.mapUpInjective(n, x);
      d_im.lemmaTheoryInference(&upInference);
    }
  }
  else
  {
    for (const Node& x : upwards)
    {
      if (members && (!isMember(x, n[1]) || !usesMapUpElement(n, x)))
      {
        continue;
      }
      InferInfo upInference = d_ig.mapUp1(n, x);
      d_im.lemmaTheoryInference(&upInference);
    }
    if (options().bags.bagsFoldSolver)
    {
      // the multiplicity of y in (bag.map f A) is a sum over A, which the
      // fold solver reasons about
      for (const Node& z : downwards)
      {
        Node y = d_state.getRepresentative(z);
        if (members && !usesMapElement(n, mapSkolem, y))
        {
          continue;
        }
        InferInfo count = d_ig.mapCount(n, y, d_fold.mkMapCount(n, y));
        d_im.lemmaTheoryInference(&count);
      }
      return;
    }

    for (const Node& z : downwards)
    {
      Node y = d_state.getRepresentative(z);
      if (!d_mapCache.count(n))
      {
        std::shared_ptr<context::CDHashMap<Node, std::pair<Node, Node>>> nMap =
            std::make_shared<context::CDHashMap<Node, std::pair<Node, Node>>>(
                userContext());
        d_mapCache[n] = nMap;
      }
      if (!d_mapCache[n].get()->count(y))
      {
        auto [downInference, uf, preImageSize] = d_ig.mapDown(n, y);
        d_im.lemmaTheoryInference(&downInference);
        std::pair<Node, Node> yPair = std::make_pair(uf, preImageSize);
        d_mapCache[n].get()->insert(y, yPair);
      }

      context::CDHashMap<Node, std::pair<Node, Node>>::iterator it =
          d_mapCache[n].get()->find(y);

      auto [uf, preImageSize] = it->second;

      for (const Node& x : upwards)
      {
        InferInfo upInference = d_ig.mapUp2(n, uf, preImageSize, y, x);
        d_im.lemmaTheoryInference(&upInference);
      }
    }
  }
}

void BagSolver::checkFilter(Node n)
{
  Assert(n.getKind() == Kind::BAG_FILTER);

  set<Node> elements;
  const set<Node>& downwards = d_state.getElements(n);
  const set<Node>& upwards = d_state.getElements(n[1]);
  elements.insert(downwards.begin(), downwards.end());
  elements.insert(upwards.begin(), upwards.end());

  for (const Node& e : elements)
  {
    InferInfo i = d_ig.filterDown(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.filterUp(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::preferSingleOccurrence(const Node& bag, const Node& e)
{
  // The multiplicity of a row of a product is the product of two
  // multiplicities, which is not linear. First try with the rows of the
  // arguments occurring at most once.
  NodeManager* nm = nodeManager();
  Node count = nm->mkNode(Kind::BAG_COUNT, e, bag);
  Node atMostOnce = rewrite(nm->mkNode(Kind::LEQ, count, d_one));
  if (atMostOnce.isConst() || d_singleOccurrence.contains(atMostOnce))
  {
    return;
  }
  d_singleOccurrence.insert(atMostOnce);
  Node split = nm->mkNode(Kind::OR, atMostOnce, atMostOnce.notNode());
  if (d_im.lemma(split, InferenceId::BAGS_PRODUCT_SINGLE))
  {
    d_im.preferPhase(atMostOnce, true);
  }
}

void BagSolver::checkProduct(Node n)
{
  Assert(n.getKind() == Kind::TABLE_PRODUCT);
  const set<Node>& elementsA = d_state.getElements(n[0]);
  const set<Node>& elementsB = d_state.getElements(n[1]);
  if (options().bags.bagsFoldSolver)
  {
    for (const Node& e1 : elementsA)
    {
      preferSingleOccurrence(n[0], d_state.getRepresentative(e1));
    }
    for (const Node& e2 : elementsB)
    {
      preferSingleOccurrence(n[1], d_state.getRepresentative(e2));
    }
  }

  for (const Node& e1 : elementsA)
  {
    for (const Node& e2 : elementsB)
    {
      InferInfo i = d_ig.productUp(
          n, d_state.getRepresentative(e1), d_state.getRepresentative(e2));
      d_im.lemmaTheoryInference(&i);
    }
  }

  std::set<Node> elements = d_state.getElements(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.productDown(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkJoin(Node n)
{
  Assert(n.getKind() == Kind::TABLE_JOIN);
  const set<Node>& elementsA = d_state.getElements(n[0]);
  const set<Node>& elementsB = d_state.getElements(n[1]);

  for (const Node& e1 : elementsA)
  {
    for (const Node& e2 : elementsB)
    {
      InferInfo i = d_ig.joinUp(
          n, d_state.getRepresentative(e1), d_state.getRepresentative(e2));
      d_im.lemmaTheoryInference(&i);
    }
  }

  std::set<Node> elements = d_state.getElements(n);
  for (const Node& e : elements)
  {
    InferInfo i = d_ig.joinDown(n, d_state.getRepresentative(e));
    d_im.lemmaTheoryInference(&i);
  }
}

void BagSolver::checkGroup(Node n)
{
  Assert(n.getKind() == Kind::TABLE_GROUP);

  InferInfo empty = d_ig.groupEmpty(n);
  d_im.lemmaTheoryInference(&empty);

  Node part = d_ig.defineSkolemPartFunction(n);

  const set<Node>& elementsA = d_state.getElements(n[0]);
  std::shared_ptr<context::CDHashSet<Node>> skolems =
      d_state.getPartElementSkolems(n);
  for (const Node& a : elementsA)
  {
    if (skolems->contains(a))
    {
      // skip skolem elements that were introduced by groupPartCount below.
      continue;
    }
    Node aRep = d_state.getRepresentative(a);
    InferInfo i = d_ig.groupUp1(n, aRep, part);
    d_im.lemmaTheoryInference(&i);
    i = d_ig.groupUp2(n, aRep, part);
    d_im.lemmaTheoryInference(&i);
  }

  std::set<Node> parts = d_state.getElements(n);
  for (std::set<Node>::iterator partIt1 = parts.begin(); partIt1 != parts.end();
       ++partIt1)
  {
    Node part1 = d_state.getRepresentative(*partIt1);
    std::vector<Node> partEqc;
    d_state.getEquivalenceClass(part1, partEqc);
    bool newPart = true;
    for (Node p : partEqc)
    {
      if (p.getKind() == Kind::APPLY_UF && p.getOperator() == part)
      {
        newPart = false;
      }
    }
    if (newPart)
    {
      // only apply the groupPartCount rule for a part that does not have
      // nodes of the form (part x) introduced by the group up rule above.
      InferInfo partCardinality = d_ig.groupPartCount(n, part1, part);
      d_im.lemmaTheoryInference(&partCardinality);
    }

    std::set<Node> partElements = d_state.getElements(part1);
    for (std::set<Node>::iterator i = partElements.begin();
         i != partElements.end();
         ++i)
    {
      Node x = d_state.getRepresentative(*i);
      if (!skolems->contains(x))
      {
        // only apply down rules for elements not generated by groupPartCount
        // rule above
        InferInfo down = d_ig.groupDown(n, part1, x, part);
        d_im.lemmaTheoryInference(&down);
      }

      std::set<Node>::iterator j = i;
      ++j;
      while (j != partElements.end())
      {
        Node y = d_state.getRepresentative(*j);
        // x, y should have the same projection
        InferInfo sameProjection =
            d_ig.groupSameProjection(n, part1, x, y, part);
        d_im.lemmaTheoryInference(&sameProjection);
        ++j;
      }

      for (const Node& a : elementsA)
      {
        Node y = d_state.getRepresentative(a);
        if (x != y)
        {
          // x, y should have the same projection
          InferInfo samePart = d_ig.groupSamePart(n, part1, x, y, part);
          d_im.lemmaTheoryInference(&samePart);
        }
      }
    }
  }
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal
