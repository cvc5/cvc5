/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Entailment tests involving regular expressions.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__STRINGS__REGEXP_ENTAIL_H
#define CVC5__THEORY__STRINGS__REGEXP_ENTAIL_H

#include <climits>
#include <utility>
#include <vector>

#include "expr/attribute.h"
#include "theory/strings/arith_entail.h"
#include "theory/strings/rewrites.h"
#include "theory/theory_rewriter.h"
#include "theory/type_enumerator.h"

namespace cvc5::internal {
namespace theory {
namespace strings {

class RegExpEntail
{
 public:
  RegExpEntail(NodeManager* nm, Rewriter* r);
  /** simple regular expression consume
   *
   * This method is called when we are rewriting a membership of the form
   *   s1 ++ ... ++ sn in r1 ++ ... ++ rm
   * We have that mchildren consists of the strings s1...sn, and children
   * consists of the regular expressions r1...rm.
   *
   * This method tries to strip off parts of the concatenation terms. It updates
   * the vectors such that the resulting vectors are such that the membership
   * mchildren[n'...n''] in children[m'...m''] is equivalent to the input
   * membership. The argument dir indicates the direction to consider, where
   * 1 means strip off the front, 0 off the back, and < 0 off of both.
   *
   * If this method returns the false node, then we have inferred that no
   * string in the language of r1 ++ ... ++ rm is a prefix (when dir!=0) or
   * suffix (when dir!=1) of s1 ++ ... ++ sn. Otherwise, it returns the null
   * node.
   *
   * For example, given input
   *   mchildren = { "ab", x }, children = { [["a"]], ([["cd"]])* } and dir = 1,
   * this method updates:
   *   mchildren = { "b", x }, children = { }
   * and returns null.
   *
   * For example, given input
   *   { x, "abb", x }, { [[x]], ["a"..."b"], allchar, [[y]], [[x]]} and dir=-1,
   * this method updates:
   *   { "b" }, { [[y]] }
   * where [[.]] denotes str.to_re, and returns null.
   *
   * Notice that the above requirement for returning false is stronger than
   * determining that s1 ++ ... ++ sn in r1 ++ ... ++ rm is equivalent to false.
   * For example, for input "bb" in "b" ++ ( "a" )*, we do not return false
   * since "b" is in the language of "b" ++ ( "a" )* and is a prefix of "bb".
   * We do not return false even though the above membership is equivalent
   * to false. We do this because the function is used e.g. to test whether a
   * possible unrolling leads to a conflict. This is demonstrated by the
   * following examples:
   *
   * For example, given input
   *   { "bb", x }, { "b", ("a")* } and dir=-1,
   * this method updates:
   *   { "b", x }, { }
   * and returns null.
   *
   * For example, given input
   *   { "cb", x }, { "b", ("a")* } and dir=-1,
   * this method returns false.
   *
   * Notice that based on this, we can determine that:
   *   "cb" ++ x  in ( "b" ++ ("a")* )*
   * is equivalent to false, whereas we cannot determine that:
   *   "bb" ++ x  in ( "b" ++ ("a")* )*
   * is equivalent to false.
   */
  static Node simpleRegexpConsume(NodeManager* nm,
                                  std::vector<Node>& mchildren,
                                  std::vector<Node>& children,
                                  int dir = -1);
  /**
   * Is t a constant regular expression? A constant regular expression
   * is one with no non-constant (RE or string subterms) and does not contain
   * any non-standard RE terms like re.range applied to non-character
   * arguments. Moreover, it does not contain any of the operators that are
   * eliminated by the rewriter (re.all, re.diff, re.+, re.opt, re.loop,
   * re.^). Constant regular expressions are those that can be given to
   * testConstStringInRegExp.
   */
  static bool isConstRegExp(TNode t);

  /** Input of a bounded chain of literal letter replacements, or null. */
  static TNode getMapInput(TNode t);

  /**
   * Can we refute membership and eq by cancelling the common output of
   * two word maps on the same input? A false result is inconclusive.
   */
  static bool checkMapConflict(TNode membership, TNode eq);
  /**
   * Is the regular expression r nullable, i.e. does it contain the empty
   * string? Note that r is *not* required to be a constant regular expression.
   *
   * If this method returns true, then res is updated to whether r contains the
   * empty string. If this method returns false, then whether r is nullable
   * could not be determined.
   *
   * The cases handled by this method are intentionally kept in sync with the
   * $re_nullable program of the cpc signature, which is used to check
   * applications of ProofRewriteRule::STR_IN_RE_EVAL. In particular, we fail
   * for (str.to_re s) for non-constant s, as well as for regular expression
   * kinds not covered by that program, e.g. re.loop.
   */
  static bool isNullable(TNode r, bool& res);
  /**
   * Does the substring of s occur in constant regular expression r?
   */
  static bool testConstStringInRegExp(String& s, TNode r);
  /** Does regular expression node have (str.to.re "") as a child? */
  static bool hasEpsilonNode(TNode node);
  /** get length for regular expression
   *
   * Given regular expression n, if this method returns a non-null value c, then
   * x in n entails len( x ) = c.
   */
  static Node getFixedLengthForRegexp(TNode n);

  /**
   * Get constant lower or upper bound on the lengths of strings that occur in
   * regular expression n. Return null if a constant bound cannot be determined.
   * This method will always worst case return 0 as a lower bound.
   */
  Node getConstantBoundLengthForRegexp(TNode n, bool isLower) const;
  /**
   * Returns true if we can show that the regular expression `r1` includes
   * the regular expression `r2` (i.e. `r1` matches a superset of sequences
   * that `r2` matches). This method only works on a fragment of regular
   * expressions, specifically regular expressions that pass the
   * `isSimpleRegExp` check.
   *
   * @param r1 The regular expression that may include `r2` (must be in
   *           rewritten form)
   * @param r2 The regular expression that may be included by `r1` (must be
   *           in rewritten form)
   * @return True if the inclusion can be shown, false otherwise
   */
  static bool regExpIncludes(Node r1,
                             Node r2,
                             std::map<std::pair<Node, Node>, bool>& cache);
  /** Same as above, without cache */
  static bool regExpIncludes(Node r1, Node r2);
  /**
   * Get generalized constant regular expression.
   * Given a (possibly non-constant) string, return the most specific regular
   * expression that is constant and contains the string. For example, given
   * (str.++ x "A" y), this method returns (re.++ Sigma* (str.to_re "A")
   * Sigma*). If the regular expression is equivalent to Sigma*, the null node
   * is returned.
   */
  Node getGeneralizedConstRegExp(const Node& n);

 private:
  /**
   * Does the substring of s starting at index_start occur in constant regular
   * expression r?
   */
  static bool testConstStringInRegExpInternal(String& s,
                                              unsigned index_start,
                                              TNode r);
  /** Set bound cache, used for getConstantBoundLengthForRegexp */
  static void setConstantBoundCache(TNode n, Node ret, bool isLower);
  /**
   * Get bound cache, store in c and return true if the bound for n has been
   * computed. Used for getConstantBoundLengthForRegexp.
   */
  static bool getConstantBoundCache(TNode n, bool isLower, Node& c);
  /** Arithmetic entailment module */
  ArithEntail d_aent;
  /** Common constants */
  Node d_zero;
  Node d_one;
};

}  // namespace strings
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__STRINGS__REGEXP_ENTAIL_H */
