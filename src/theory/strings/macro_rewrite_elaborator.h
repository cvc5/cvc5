/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Methods for elaborating MACRO_STR_* and related string proof rewrites.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__STRINGS__MACRO_REWRITE_ELABORATOR_H
#define CVC5__THEORY__STRINGS__MACRO_REWRITE_ELABORATOR_H

#include <vector>

#include "proof/proof.h"
#include "smt/env_obj.h"

namespace cvc5::internal {
namespace theory {
namespace strings {

/**
 * Methods for elaborating string-specific macro proof rewrites. This class is
 * called during RARE proof reconstruction.
 */
class MacroRewriteElaborator : protected EnvObj
{
 public:
  /** Constructor */
  MacroRewriteElaborator(Env& env);
  ~MacroRewriteElaborator();
  /**
   * Elaborate a rewrite eq that was proven by a string-related macro rewrite
   * rule.
   *
   * @param cdp The proof to add to.
   * @param id The (macro) rewrite id that proved the rewrite.
   * @param eq The rewrite proven.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofFor(CDProof* cdp, ProofRewriteRule id, const Node& eq);

 private:
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL.
   *
   * This takes an equality of the form (r t1 t2) = c, where r is an arithmetic
   * relation and c is a Boolean constant. This elaboration consists of several
   * steps, roughly in five steps:
   * - Normalize the relation r to >= or =.
   * - Unfold str.len applications in t1 and t2.
   * - Normalize the relation to one comparing with zero, e.g. (- t1 t2) >= 0.
   * - Find an approximation for e.g. (- t1 t2) based on Noetzli et al CAV
   *   2019, using ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX.
   * - Prove the approximation using
   *   ProofRewriteRule::ARITH_STRING_PRED_ENTAIL.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForArithStringPredEntail(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForReInterUnionInclusion(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForReInterUnionConstElim(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForSubstrStripSymLength(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrIndexofStripSymLength(CDProof* cdp, const Node& eq);
  /**
   * Add a proof of (= s t) to cdp, where t is a concatenation that is
   * equivalent to s modulo ACI or splitting word constants.
   * @return true if successful.
   */
  bool ensureProofForConcatRegroup(CDProof* cdp, const Node& s, const Node& t);
  /**
   * Add a proof of eq to cdp, where eq is of the form (= (f s u1 ... un) r),
   * by regrouping the first argument s of f to cm, i.e. we prove
   *   (f s u1 ... un) = (f cm u1 ... un)
   * via congruence and ensureProofForConcatRegroup, and rely on the rewrite
   *   (f cm u1 ... un) = r
   * being proven by a RARE rule.
   *
   * @return true if successful. This method returns false if cm is s, as the
   * rewrite is then already the rewrite that is proven by a RARE rule.
   */
  bool ensureProofForRegroupFirstArg(CDProof* cdp,
                                     const Node& eq,
                                     const Node& cm);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX. We strip one
   * character at a time, using str-indexof-strip-char-pre.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrIndexofStripConstPrefix(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT. We split one character at a
   * time, using str-contains-cnst-split-leq-one and str-contains-char.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrCtnConstSplit(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrEqLenUnifyPrefix(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrEqLenUnify(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_SPLIT_CTN or
   * ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS.
   *
   * @param id The macro rule we are expanding.
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_SPLIT_CTN or
   * ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForOverlap(ProofRewriteRule id, CDProof* cdp, const Node& eq);
  /**
   * Add a step to cdp proving eq by the RARE rule id, applied to the
   * substitution subs for its variables. The conditions of the rule are
   * added as trusted steps to be proven by rewriting.
   *
   * @param cdp The proof to add to.
   * @param eq The equality to prove.
   * @param id The RARE rule.
   * @param subs The terms to substitute for the variables of id.
   * @return true if eq is the conclusion of id for subs, in which case a step
   * was added to cdp.
   */
  bool addDslRewriteStep(CDProof* cdp,
                         const Node& eq,
                         ProofRewriteRule id,
                         const std::vector<Node>& subs);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS, in the case where it cannot
   * be proven by a single application of the str-overlap-endpoints-* rules.
   * This is the case if a constant was stripped only partially and the
   * stripped part overlaps with the second argument when considered in
   * isolation, e.g. (str.contains (str.++ "aa" x) "ab") is rewritten to
   * (str.contains (str.++ "a" x) "ab"), or if a component (str.from_int n)
   * was stripped. We strip constants one character at a time, where each step
   * is justified by the RARE rules str-contains-strip-char-pre/post or
   * str-replace-strip-char-pre/post, and str.from_int components of
   * str.contains via the RARE rules
   * str-contains-strip-from-int-pre/post/post-char. We do not handle stripping
   * constants from the end of str.indexof terms here, nor sequence terms.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS.
   * @param nb The components stripped from the beginning of the first
   * argument of eq[0], as computed by rewriteViaMacroStrStripEndpoints.
   * @param ne The components stripped from the end of the first argument of
   * eq[0], as computed by rewriteViaMacroStrStripEndpoints.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStripEndpointsStepwise(CDProof* cdp,
                                            const Node& eq,
                                            const std::vector<Node>& nb,
                                            const std::vector<Node>& ne);
  /**
   * Helper for ensureProofForStripEndpointsStepwise, which strips the next
   * character c from the beginning of the first argument of a str.replace
   * term, where a non-empty constant pre was already stripped from it.
   * The current term curr is (str.++ pre (str.replace (str.++ c hay) s r)).
   * We prove that curr is equal to (str.++ pre' (str.replace hay s r)), where
   * pre' is the constant (str.++ pre c). We apply str-replace-strip-char-pre
   * to the str.replace term and lift it to curr via congruence, and merge c
   * into pre via ACI_NORM, EVALUATE and congruence.
   *
   * @param cdp The proof to add to.
   * @param curr The current term, which is updated to the result.
   * @param pre The constant already stripped from the beginning.
   * @param c The character to strip.
   * @param hay The components of the first argument of the str.replace term
   * after c is stripped.
   * @param transEq The steps of the overall transitivity proof, which we
   * append the equalities proven by this method to.
   */
  void addReplaceStripStepUnderPrefix(CDProof* cdp,
                                      Node& curr,
                                      const Node& pre,
                                      const Node& c,
                                      const std::vector<Node>& hay,
                                      std::vector<Node>& transEq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_COMPONENT_CTN.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_COMPONENT_CTN.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrComponentCtn(CDProof* cdp, const Node& eq);
  /**
   * Same as above, for the case where eq rewrites an application of
   * str.replace, i.e. eq is of the form
   *   (= (str.replace t s r) (str.++ (str.replace t1 s r) t2))
   * where t is equivalent to (str.++ t1 t2) and s is a suffix of t1.
   */
  bool ensureProofForStrReplaceComponentCtn(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_COMPONENT_NCTN, i.e.
   * (str.contains t (str.++ s_1 ... s_n)) = false. We find a constant
   * component s_i of length greater than one such that (str.contains t s_i)
   * rewrites to false, and apply the RARE rule str-contains-concat-find-contra
   * with z := s_i. We do not rely on RARE matching here, since it splits
   * string constants into characters and hence cannot match z to s_i.
   * For n = 1, strip endpoints of t and prove non-containment in the
   * remaining components.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_COMPONENT_NCTN.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrComponentNctn(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrConstNCtnConcat(CDProof* cdp, const Node& eq);
  /**
   * Elaborate a rewrite eq that was proven by
   * ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION.
   *
   * @param cdp The proof to add to.
   * @param eq The rewrite proven by
   * ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForStrInReInclusion(CDProof* cdp, const Node& eq);
  /**
   * Add to cdp a proof of eq from free assumption eqi, where eqi is the result
   * of term conversion via ProofRewriteDbNodeConverter.
   *
   * @param cdp The proof to add to.
   * @param eq The original equality.
   * @param eqi The equality after conversion.
   */
  void ensureProofForEncodeTransform(CDProof* cdp,
                                     const Node& eq,
                                     const Node& eqi);
  /**
   * @param cdp The proof to add to.
   * @param eq The rewrite that can be proven by ProofRule::ARITH_POLY_NORM_REL.
   * @return true if added a closed proof of eq to cdp.
   */
  bool ensureProofForArithPolyNormRel(CDProof* cdp, const Node& eq);
  /**
   * Prove that any string term is in a regular expression that characterizes
   * it. Return the proven regular expression. For example, given
   * (str.++ x "A" y), this method returns
   * (str.in_re (str.++ x "A" y) (re.++ Sigma* (str.to_re "A") Sigma*)).
   */
  Node proveGeneralReMembership(CDProof* cdp, const Node& n);
  /**
   * Prove symmetry of equality eq, in particular this proves eq[1] == eq[0]
   * where eq is an equality and adds it to cdp.
   */
  Node proveSymm(CDProof* cdp, const Node& eq);
  /**
   * Assuming cdp has proofs of (=> A B) and (=> B A), this ensures we
   * have a proof of (= A B).
   */
  Node proveDualImplication(CDProof* cdp,
                            const Node& impl,
                            const Node& implRev);
};

}  // namespace strings
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__STRINGS__MACRO_REWRITE_ELABORATOR_H */
