/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * E-matching utility.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__QUANTIFIERS__INDUCTION__E_MATCH_H
#define CVC5__THEORY__QUANTIFIERS__INDUCTION__E_MATCH_H

#include <iosfwd>
#include <memory>
#include <optional>
#include <unordered_map>
#include <utility>
#include <vector>

#include "expr/node.h"
#include "expr/subs.h"
#include "theory/uf/equality_engine.h"

namespace cvc5::internal::theory::quantifiers::induction {

/**
 * Decides which members of an equivalence class EMatch may use as candidates
 * for matching.
 */
class CandidateCallback
{
 public:
  CandidateCallback() {}
  virtual ~CandidateCallback() {}
  virtual bool consider(TNode cand) = 0;
};

/**
 * E-matching utility.
 *
 * The inputs are:
 *
 * - A term d_pat which may or may not contain variables.  Any nodes with kind
 * BOUND_VARIABLE in d_pat are treated as pattern variables.
 * - An equivalence class d_eqc to match d_pat against.
 * - A pointer to an equality engine d_ee.
 * - A predicate that decides which terms to use for e-matching and which ones
 * to ignore.
 *
 * The output is a stream of substitutions where each substitution d_subs
 * satisfies the property that d_subs.apply(d_pat), while it may not be known to
 * d_ee, is entailed to be equivalent to d_eqc.
 *
 * We first compute a sequence d_subPats of n-many complex patterns where
 * d_subPats.at(0) = d_pat and d_subPats.at(1) through d_subPats.at(n-1) are the
 * complex patterns that occur as proper subterms of d_pat in left-to-right
 * breadth-first order.
 *
 * Each complex pattern object subPatObj in d_subPats tracks:
 *
 * - **d_pat**.  The pattern that subPatObj holds, we'll call this subPat.
 * - **d_cands**.  The ground terms available to match against.  Each element
 * cand of d_cands has the same function symbol as d_pat and for each index i in
 * d_groundPosns we have that d_pat[i] and cand[i] are either identical or
 * equivalent in d_ee.
 * - **d_nextCandPosn**.  subPat is currently matched against
 * d_cands[d_nextCandPosn - 1].
 * - **d_subPatPosns**.  Collection of indices i such that subPat[i] is a
 * complex pattern.
 * - **d_subPatIdxs**.  Suppose d_subPatIdxs[i] is the natural number j.  Let
 * ch, short for child, be subPat[d_subPatPosns[i]].  ch is two things (1) a
 * complex pattern and (2) a subterm of the input pattern.  It follows that ch
 * must be in d_subPats.  j tells us where to find it: d_subPats[j] points to
 * ch.
 * - **d_varPosns**.  Collection of indices i such that subPat[i] is a pattern
 * variable.
 * - **d_groundPosns**.  Collection of indices i such that subPat[i] is a ground
 * term and therefore is not a pattern.
 * - **d_boundPosns**.  Collection whose elements make a subset of the elements
 * in d_varPosns.  Index i is in d_boundPosns iff when matching d_pat with the
 * chosen candidate (d_cands[d_nextCandPosn - 1]) we added a mapping for the
 * pattern variable d_pat[i] to d_subs.
 *
 * We build d_subs by moving left-to-right through d_subPats.
 * We track our position with d_cursor whose initial value is 0.
 * When d_cursor equals n we return d_subs and backtrack the current state to
 * prime ourselves to discover the next substitution in the stream.
 *
 * **How can we increase d_cursor?**
 *
 * - Let subPatObj be d_subPats[d_cursor].
 * - Let subPat be subPatObj->d_pat.
 * - Let posn be subPatObj->d_nextCandPosn.
 * - Let cand be subPatObj->d_cands[posn].  This assumes
 * subPatObj->d_nextCandPosn < d_cands.size().
 *
 * We can increase d_cursor by successfully shallow-matching subPat with cand.
 * By *shallow-matching* we mean possibly extending d_subs with new mappings
 * such that the images under d_subs of the immediate children of subPat that
 * are pattern variables are equivalent to the corresponding children of cand in
 * d_ee. Formally, we mean extending d_subs such that d_subs.apply(subPat[i]) is
 * equivalent to cand[i] in d_ee for each index i in subPatObj->d_varPosns.  If
 * the shallow match succeeds we should do all of the tasks below:
 *
 * - Populate subPatObj->d_boundPosns.
 * - Increment subPatObj->d_nextCandPosn by 1 so that it tags the *next*
 * candidate to try.
 * - Increment d_cursor by 1.
 * - For each i in subPatObj->d_subPatPosns initialize the object corresponding
 * to subPat[i] in d_subPats with the equivalence class of cand[i].
 *
 * If we cannot shallow-match subPat with cand we bump subPatObj->d_nextCandPosn
 * by 1 and try to shallow-match subPat with the next candidate.  In the next
 * section we deal with the case where we're out of candidates to match.
 *
 * **When should we decrease d_cursor?**
 *
 * - Let subPatObj be d_subPats[d_cursor].
 * - Let posn be subPatObj->d_nextCandPosn.
 *
 * If posn = subPatObj->d_cands.size() then our queue of candidates is empty. We
 * should do the following provided d_cursor is greater than 0:
 *
 * - Set subPatObj->d_nextCandPosn to 0 so that if we ever revisit subPatObj we
 * approach it with fresh eyes and it's not already in a failed state.
 * - Look to Invariant 1 to realize that d_subPats[d_cursor - 1] might have made
 * a contribution to d_subs.  Backtrack d_subPats[d_cursor - 1].
 * - Decrement d_cursor by 1.
 *
 * **What if we must decrease d_cursor but it's 0?**
 * We return a special value to indicate that we cannot find more substitutions.
 *
 * **Invariant 1.**
 *
 * For any i where d_cursor < i < n we have that d_subPats[i] makes no
 * contribution whatsoever to d_subs.  To phrase it a little differently for any
 * i where d_cursor < i < n we have that d_subPats[i]->d_boundPosns is empty.
 *
 * **Invariant 2.**
 *
 * - Let i be any index such that 0 <= i < d_cursor.
 * - Let subPatObj be d_subPats[i].
 * - Let subPat be subPatObj->d_pat.
 * - Let posn be subPatObj->d_nextCandPosn.
 * - Let cand be subPatObj->d_cands[posn - 1].
 *
 * subPat is currently matched against cand which means that for any j where 0
 * <= j < subPat.getNumChildren() we have:
 *
 * - If subPat[j] is a ground term then it's either identical to cand[j] or
 * equivalent to cand[j] in d_ee.
 * - If subPat[j] is a pattern variable then its image under d_subs is
 * equivalent to cand[j] in d_ee.
 * - If subPat[j] is a complex pattern and ch is the (pointer to the) object
 * corresponding to it in d_subPats then ch->d_cands is a subset of the
 * equivalence class of cand[j].
 */
class EMatch
{
 public:
  using MaybeSubs = std::optional<Subs>;

  /**
   * We require (1) ee and callback must not be null,
   * (2) ee and callback must outlive the EMatch object,
   * (3) every operator that occurs in pat must have been added as a function
   * kind in ee.
   * Requirement (3) ensures that for any candidate term with the same operator
   * as some subterm of pat all immediate children of the candiate will be known
   * to the equality engine.
   */
  EMatch(const TNode pat,
         CandidateCallback* callback,
         theory::eq::EqualityEngine* ee);
  /**
   * Sets up this object to match d_pat with eqc.
   * We require that eqc is the representative of its equivalence class in d_ee.
   * We also require that d_ee is consistent when reset() is called.
   */
  void reset(const TNode eqc);
  /**
   * Returns an empty optional if this utility cannot find a substitution that
   * makes d_pat equivalent to d_eqc .
   * Otherwise returns an optional that contains a substitution sigma such
   * that sigma applied to d_pat is equivalent to d_eqc.
   * We require that d_ee does not change while the output of
   * next() is being read.
   * When d_pat is not a pattern, in other words when it doesn't contain any
   * pattern variables, next() might yield an empty substitution which indicates
   * d_pat is equivalent to the representative passed in the most recent call to
   * reset().
   * Given a particular d_pat and equivalence class, next() might produce the
   * same substitution more than once. next() might also produce equivalent
   * substitutions.  For example, when asked to match the pattern variable x
   * with the equivalence class representative d whose class contains another
   * term e, next() currently outputs the substitution {x -> d} as well as the
   * substitution {x -> e}.
   */
  MaybeSubs next();

 private:
  class Pattern;

  using Positions = std::vector<size_t>;
  using Job = std::pair<size_t, Node>;
  using Jobs = std::vector<Job>;
  using MaybeJobs = std::optional<Jobs>;
  using PositionToNode = std::unordered_map<size_t, Node>;
  using MaybePositionToNode = std::optional<PositionToNode>;
  using ostream = std::ostream;
  using EqualityEngine = theory::eq::EqualityEngine;
  using EqClassIterator = theory::eq::EqClassIterator;
  using Indices = std::vector<size_t>;
  using Nodes = std::vector<Node>;
  using Patterns = std::vector<std::unique_ptr<Pattern>>;
  using PositionToIndex = std::vector<size_t>;

  /**
   * We want to produce substitutions sigma such that sigma applied to
   * d_pat will be equivalent to a term eventually provided to reset().
   * The image of d_pat under sigma is not guaranteed to be in the equality
   * engine.
   */
  Node d_pat;
  /**
   * We will not use members of `d_eqc` for which d_callback.consider()
   * returns false.
   */
  CandidateCallback* d_callback;
  EqualityEngine* d_ee;
  /**
   * The sub-patterns of `d_pat`.
   *
   * The i th sub-pattern of `d_pat` that appears in a left-to-right
   * breadth-first traversal of `d_pat` will be placed at index i.
   *
   * d_pat == d_subPats.at(0)
   */
  Patterns d_subPats;
  /**
   * d_cursor starts at 0 and is incremented when the matching task at
   * d_subPats[d_cursor] is successful.  When d_cursor equals d_subPats.size()
   * it means our e-matching attempt has succeeded.
   */
  size_t d_cursor;
  /**
   * The current substitution.
   */
  Subs d_subs;

  void debugPrintState(ostream& out);
  void debugPrintCandidate(const size_t patternPosition, ostream& out);
  void populateSubPats();

  class Pattern
  {
   public:
    /**
     * We want to find matches for this d_pat.
     */
    Node d_pat;
    /**
     * We want to try matching d_pat against all these terms.
     */
    Nodes d_cands;
    /**
     * When next() is called we will try to match d_pat with
     * d_cands[d_nextCandPosn].
     */
    size_t d_nextCandPosn;

    explicit Pattern(const TNode pat);
    void addChildren(Patterns& subPats);
    void reset(const TNode eqc,
               CandidateCallback* callback,
               EqualityEngine* ee);
    MaybeJobs next(Subs& subs, EqualityEngine* ee);
    void backtrack(Subs& subs);

   private:
    /**
     * i is in d_subPatPosns if and only if d_pat[i] has a matchable variable as
     * a proper subterm.
     */
    Positions d_subPatPosns;
    /**
     * i is in d_varPosns if and only if d_pat[i] is a matchable variable.
     */
    Positions d_varPosns;
    /**
     * i is in d_groundPosns if and only if d_pat[i] is not a matchable variable
     * and does not contain a matchable variable as a proper subterm.
     */
    Positions d_groundPosns;
    /**
     * i is in d_boundPosns if and only if this Pattern object has added a
     * mapping for d_pat[i] to its owner's d_subs.
     */
    Positions d_boundPosns;
    /**
     * Let `ematch` denote the EMatch object that owns this Pattern object.
     *
     * For all values of i between 0 and (d_subPatPosns.size() - 1), inclusive,
     * we require that ematch.d_subPats[d_subPatIdxs[i]] is a pointer to
     * the Pattern object for d_pat[d_subPatPosns[i]].
     */
    Indices d_subPatIdxs;

    void populateSubPatVarGroundPosns();
    void populateCands(const TNode eqc,
                       CandidateCallback* callback,
                       EqualityEngine* ee);
    bool checkGroundPosns(const TNode term, EqualityEngine* ee);
    MaybePositionToNode getMappings(const TNode cand,
                                    Subs& subs,
                                    EqualityEngine* ee);
    void commitMappings(const PositionToNode& mappings, Subs& subs);
    Jobs getNewJobs(const TNode cand, EqualityEngine* ee);
    static void debugPrintPosns(const Positions& posns,
                                const TNode term,
                                ostream& out);
  };
};

}  // namespace cvc5::internal::theory::quantifiers::induction

#endif /* CVC5__THEORY__QUANTIFIERS__E_MATCH_H */
