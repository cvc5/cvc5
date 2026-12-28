/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Simplifications for ITE expressions.
 *
 * This module implements preprocessing phases designed to simplify ITE
 * expressions.  Based on:
 * Kim, Somenzi, Jin.  Efficient Term-ITE Conversion for SMT.  FMCAD 2009.
 * Burch, Jerry.  Techniques for Verifying Superscalar Microprocessors.  DAC
 *'96
 */

#include "cvc5_private.h"

#ifndef CVC5__ITE_UTILITIES_H
#define CVC5__ITE_UTILITIES_H

#include <unordered_map>
#include <vector>

#include "expr/node.h"
#include "smt/env_obj.h"
#include "util/hash.h"
#include "util/statistics_stats.h"

namespace cvc5::internal {

namespace preprocessing {

class AssertionPipeline;

namespace util {

class ITECompressor;
class ITESimplifier;
class ITECareSimplifier;

/**
 * A caching visitor that computes whether a node contains a term ite.
 */
class ContainsTermITEVisitor
{
 public:
  ContainsTermITEVisitor();
  ~ContainsTermITEVisitor();

  /** returns true if a node contains a term ite. */
  bool containsTermITE(TNode n);

  /** Garbage collects the cache. */
  void garbageCollect();

  /** returns the size of the cache. */
  size_t cache_size() const { return d_cache.size(); }

 private:
  typedef std::unordered_map<Node, bool> NodeBoolMap;
  NodeBoolMap d_cache;
};

class ITEUtilities : protected EnvObj
{
 public:
  ITEUtilities(Env& env);
  ~ITEUtilities();

  Node simpITE(TNode assertion);

  bool simpIteDidALotOfWorkHeuristic() const;

  /**
   * Decides how equalities between ConstantIte trees and constants in
   * assertions are encoded by simpITE, see ITESimplifier::chooseEncoding.
   */
  void chooseEqualityEncoding(const std::vector<Node>& assertions);

  /* returns false if an assertion is discovered to be equal to false. */
  bool compress(AssertionPipeline* assertionsToPreprocess);

  Node simplifyWithCare(TNode e);

  /**
   * Adds the definitions of the Boolean variables introduced by simpITE since
   * the last call to defs. These must be added as assertions.
   */
  void getNewDefinitions(std::vector<Node>& defs);

  void clear();

  ContainsTermITEVisitor* getContainsVisitor()
  {
    return d_containsVisitor.get();
  }

  bool containsTermITE(TNode n)
  {
    return d_containsVisitor->containsTermITE(n);
  }

 private:
  std::unique_ptr<ContainsTermITEVisitor> d_containsVisitor;
  ITECompressor* d_compressor;
  ITESimplifier* d_simplifier;
  ITECareSimplifier* d_careSimp;
};

class IncomingArcCounter
{
 public:
  IncomingArcCounter(bool skipVars = false, bool skipConstants = false);
  ~IncomingArcCounter();
  void computeReachability(const std::vector<Node>& assertions);

  inline uint32_t lookupIncoming(Node n) const
  {
    NodeCountMap::const_iterator it = d_reachCount.find(n);
    if (it == d_reachCount.end())
    {
      return 0;
    }
    else
    {
      return (*it).second;
    }
  }
  void clear();

 private:
  typedef std::unordered_map<Node, uint32_t> NodeCountMap;
  NodeCountMap d_reachCount;

  bool d_skipVariables;
  bool d_skipConstants;
};

class TermITEHeightCounter
{
 public:
  TermITEHeightCounter();
  ~TermITEHeightCounter();

  /**
   * Compute and [potentially] cache the termITEHeight() of e.
   * The term ite height equals the maximum number of term ites
   * encountered on any path from e to a leaf.
   * Inductively:
   *  - termITEHeight(leaves) = 0
   *  - termITEHeight(e: term-ite(c, t, e) ) =
   *     1 + max(termITEHeight(t), termITEHeight(e)) ; Don't include c
   *  - termITEHeight(e not term ite) = max_{c in children(e))
   * (termITEHeight(c))
   */
  uint32_t termITEHeight(TNode e);

  /** Clear the cache. */
  void clear();

  /** Size of the cache. */
  size_t cache_size() const;

 private:
  typedef std::unordered_map<Node, uint32_t> NodeCountMap;
  NodeCountMap d_termITEHeight;
}; /* class TermITEHeightCounter */

/**
 * A routine designed to undo the potentially large blow up
 * due to expansion caused by the ite simplifier.
 */
class ITECompressor : protected EnvObj
{
 public:
  ITECompressor(Env& env, ContainsTermITEVisitor* contains);
  ~ITECompressor();

  /* returns false if an assertion is discovered to be equal to false. */
  bool compress(AssertionPipeline* assertionsToPreprocess);

  /* garbage Collects the compressor. */
  void garbageCollect();

 private:
  class Statistics
  {
   public:
    IntStat d_compressCalls;
    IntStat d_skolemsAdded;
    Statistics(StatisticsRegistry& reg);
  };

  void reset();

  Node push_back_boolean(Node original, Node compressed);
  bool multipleParents(TNode c);
  Node compressBooleanITEs(Node toCompress);
  Node compressTerm(Node toCompress);
  Node compressBoolean(Node toCompress);

  Node d_true;  /* Copy of true. */
  Node d_false; /* Copy of false. */

  CVC5_UNUSED_FIELD ContainsTermITEVisitor* d_contains;  // Only used in DEBUG
  AssertionPipeline* d_assertions;
  IncomingArcCounter d_incoming;

  typedef std::unordered_map<Node, Node> NodeMap;
  NodeMap d_compressed;

  Statistics d_statistics;
}; /* class ITECompressor */

class ITESimplifier : protected EnvObj
{
 public:
  ITESimplifier(Env& env, ContainsTermITEVisitor* d_containsVisitor);
  ~ITESimplifier();

  Node simpITE(TNode assertion);

  bool doneALotOfWorkHeuristic() const;
  void clearSimpITECaches();

  /**
   * Adds the definitions of the reached literals introduced since the last
   * call to defs, see equalsConstant.
   */
  void getNewDefinitions(std::vector<Node>& defs);

  /**
   * Estimates the size of the expressions computed by
   * constantIteEqualsConstant for the ConstantIte trees in assertions, as the
   * number of pairs of an if-then-else term and one of its leaves. If it
   * exceeds --simp-ite-eq-pairs-limit, equalities between deep trees and
   * constants are encoded by reached literals instead, see equalsConstant.
   * The reached literals of a tree are specific to it, while the
   * subexpressions computed by constantIteEqualsConstant are shared by the
   * trees that share subtrees, so that the latter usually lead to shorter
   * proofs. Hence, reached literals are only used when the size of these
   * expressions, and of their flattening by the rewriter, gets prohibitive.
   */
  void chooseEncoding(const std::vector<Node>& assertions);

 private:
  using NodeVec = std::vector<Node>;
  using ConstantLeavesMap = std::unordered_map<Node, NodeVec*>;
  using NodePair = std::pair<Node, Node>;
  using NodePairHashFunction =
      PairHashFunction<Node, Node, std::hash<Node>, std::hash<Node>>;
  using NodePairMap = std::unordered_map<NodePair, Node, NodePairHashFunction>;

  class Statistics
  {
   public:
    IntStat d_maxNonConstantsFolded;
    IntStat d_unexpected;
    IntStat d_unsimplified;
    IntStat d_exactMatchFold;
    IntStat d_binaryPredFold;
    IntStat d_specialEqualityFolds;
    IntStat d_simpITEVisits;
    unsigned d_numBranches;
    unsigned d_numFalseBranches;
    unsigned d_itesMade;
    unsigned d_instance;

    HistogramStat<uint32_t> d_inSmaller;
    IntStat d_reachLiterals;
    /** The estimated size computed by chooseEncoding. */
    IntStat d_estimatedEqPairs;

    Statistics(StatisticsRegistry& reg);
  };

  inline bool containsTermITE(TNode n)
  {
    return d_containsVisitor->containsTermITE(n);
  }

  inline uint32_t termITEHeight(TNode e)
  {
    return d_termITEHeight.termITEHeight(e);
  }

  // d_constantLeaves satisfies the following invariants:
  // not containsTermITE(x) then !isKey(x)
  // containsTermITE(x):
  // - not isKey(x) then this value is uncomputed
  // - d_constantLeaves[x] == NULL, then this contains a non-constant leaf
  // - d_constantLeaves[x] != NULL, then this contains a sorted list of constant
  // leaf
  bool isConstantIte(TNode e);

  /** If its not a constant and containsTermITE(ite),
   * returns a sorted NodeVec of the leaves. */
  NodeVec* computeConstantLeaves(TNode ite);

  /* transforms */
  Node transformAtom(TNode atom);
  Node attemptConstantRemoval(TNode atom);
  Node attemptLiftEquality(TNode atom);
  Node attemptEagerRemoval(TNode atom);

  // Given ConstantIte trees lcite and rcite,
  // return a boolean expression equivalent to (= lcite rcite)
  Node intersectConstantIte(TNode lcite, TNode rcite);

  // Given ConstantIte tree cite and a constant c,
  // return a boolean expression equivalent to (= lcite c)
  Node constantIteEqualsConstant(TNode cite, TNode c);

  /**
   * Given ConstantIte tree cite and a constant c, returns a boolean expression
   * equivalent to (= cite c), which is computed by constantIteEqualsConstant
   * for shallow trees.
   *
   * For deep trees, the expression computed by constantIteEqualsConstant
   * repeats the conditions on the path from cite to each leaf c, which makes
   * the overall size quadratic in the depth of cite when it is compared to
   * many constants, e.g. for the program counter in encodings of programs.
   * Instead, this method introduces for each if-then-else term n of cite a
   * literal r_n that holds iff the evaluation of cite reaches n, and returns
   * the disjunction of (and r_p cond) over the branches of if-then-else terms
   * p whose leaf is c, where cond is the condition of p or its negation. The
   * size of all these expressions is linear in the size of cite.
   */
  Node equalsConstant(TNode cite, TNode c);

  /**
   * Computes the reached literals of the if-then-else terms of root, see
   * equalsConstant, and stores the disjuncts for each leaf of root in
   * d_reachLeafEdges.
   */
  void computeReachLiterals(TNode root);

  Node replaceOver(Node n, Node replaceWith, Node simpVar);
  Node replaceOverTermIte(Node term, Node simpAtom, Node simpVar);

  bool leavesAreConst(TNode e, theory::TheoryId tid);
  bool leavesAreConst(TNode e);

  Node simpConstants(TNode simpContext, TNode iteNode, TNode simpVar);

  Node createSimpContext(TNode c, Node& iteNode, Node& simpVar);

  Node d_true;
  Node d_false;

  ContainsTermITEVisitor* d_containsVisitor;

  TermITEHeightCounter d_termITEHeight;

  // ConstantIte is a small inductive sublanguage:
  //     constant
  // or  termITE(cnd, ConstantIte, ConstantIte)
  ConstantLeavesMap d_constantLeaves;

  // Lists all of the vectors in d_constantLeaves for fast deletion.
  std::vector<NodeVec*> d_allocatedConstantLeaves;

  uint32_t d_citeEqConstApplications;

  NodePairMap d_constantIteEqualsConstantCache;
  NodePairMap d_replaceOverCache;
  NodePairMap d_replaceOverTermIteCache;

  std::unordered_map<Node, bool> d_leavesConstCache;

  NodePairMap d_simpConstCache;
  std::unordered_map<TypeNode, Node> d_simpVars;
  Node getSimpVar(TypeNode t);

  typedef std::unordered_map<Node, Node> NodeMap;
  NodeMap d_simpContextCache;

  NodeMap d_simpITECache;
  Node simpITEAtom(TNode atom);

  /**
   * Maps each ConstantIte tree encoded by reached literals to a map from its
   * leaves to the disjuncts of its equality with that leaf, see
   * equalsConstant.
   */
  std::unordered_map<Node, std::unordered_map<Node, NodeVec>> d_reachLeafEdges;
  /** The definitions of the reached literals not yet given to the caller. */
  NodeVec d_newDefs;
  /** Whether deep trees are encoded by reached literals, see chooseEncoding */
  bool d_useReachLiterals = false;

  Statistics d_statistics;
};

class ITECareSimplifier
{
 public:
  ITECareSimplifier(NodeManager* nm);
  ~ITECareSimplifier();

  Node simplifyWithCare(TNode e);

  void clear();

 private:
  /**
   * This should always equal the number of care sets allocated by
   * this object - the number of these that have been deleted. This is
   * initially 0 and should always be 0 at the *start* of
   * ~ITECareSimplifier().
   */
  unsigned d_careSetsOutstanding;

  Node d_true;
  Node d_false;

  typedef std::unordered_map<TNode, Node> TNodeMap;

  class CareSetPtr;
  class CareSetPtrVal
  {
   public:
    bool safeToGarbageCollect() const { return d_refCount == 0; }

   private:
    friend class ITECareSimplifier::CareSetPtr;
    ITECareSimplifier& d_iteSimplifier;
    unsigned d_refCount;
    std::set<Node> d_careSet;
    CareSetPtrVal(ITECareSimplifier& simp)
        : d_iteSimplifier(simp), d_refCount(1)
    {
    }
  }; /* class ITECareSimplifier::CareSetPtrVal */

  std::vector<CareSetPtrVal*> d_usedSets;
  void careSetPtrGC(CareSetPtrVal* val) { d_usedSets.push_back(val); }

  class CareSetPtr
  {
    CareSetPtrVal* d_val;
    CareSetPtr(CareSetPtrVal* val) : d_val(val) {}

   public:
    CareSetPtr() : d_val(nullptr) {}
    CareSetPtr(const CareSetPtr& cs)
    {
      d_val = cs.d_val;
      if (d_val != nullptr)
      {
        ++(d_val->d_refCount);
      }
    }
    ~CareSetPtr()
    {
      if (d_val != nullptr && (--(d_val->d_refCount) == 0))
      {
        d_val->d_iteSimplifier.careSetPtrGC(d_val);
      }
    }
    CareSetPtr& operator=(const CareSetPtr& cs)
    {
      if (d_val != cs.d_val)
      {
        if (d_val != nullptr && (--(d_val->d_refCount) == 0))
        {
          d_val->d_iteSimplifier.careSetPtrGC(d_val);
        }
        d_val = cs.d_val;
        if (d_val != nullptr)
        {
          ++(d_val->d_refCount);
        }
      }
      return *this;
    }
    std::set<Node>& getCareSet() { return d_val->d_careSet; }

    static CareSetPtr mkNew(ITECareSimplifier& simp);
    static CareSetPtr recycle(CareSetPtrVal* val)
    {
      Assert(val != nullptr && val->d_refCount == 0);
      val->d_refCount = 1;
      return CareSetPtr(val);
    }
  }; /* class ITECareSimplifier::CareSetPtr */

  CareSetPtr getNewSet();

  typedef std::map<TNode, CareSetPtr> CareMap;
  void updateQueue(CareMap& queue, TNode e, CareSetPtr& careSet);
  Node substitute(TNode e, TNodeMap& substTable, TNodeMap& cache);
};

}  // namespace util
}  // namespace preprocessing
}  // namespace cvc5::internal

#endif
