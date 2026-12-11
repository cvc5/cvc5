/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The quantified variables of the eager E-matching core.
 *
 * Not ported from Z3: original cvc5 code.
 *
 * The ported core uses cvc5's Node as its AST; there is no port of Z3's
 * ast_manager. Z3 quantifier bodies use de Bruijn variables, and mam.cpp
 * binds pattern variables by index. cvc5 uses named bound variables, so two
 * quantifiers whose patterns are identical up to renaming would compile to
 * distinct E-matching code trees and lose all sharing. QuantifierNormalizer
 * rewrites quantifiers over a canonical pool of placeholder variables indexed
 * by de Bruijn *level*, which is both alpha-invariant (restoring Z3's sharing)
 * and capture-free.
 *
 * The other part of Z3's term representation without a direct cvc5
 * counterpart, its congruence keys, is getDecl in enode.h.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__QUANTIFIERS__EAGER__QUANTIFIER_NORMALIZER_H
#define CVC5__THEORY__QUANTIFIERS__EAGER__QUANTIFIER_NORMALIZER_H

#include <unordered_map>
#include <vector>

#include "expr/attribute.h"
#include "expr/node.h"

namespace cvc5::internal {
namespace theory::quantifiers::eager {

/**
 * Attribute holding one plus the de Bruijn level of a canonical quantified
 * variable. Zero (the default) means the node is not one.
 */
struct QuantVarLevelTag
{
};
using QuantVarLevelAttr = expr::Attribute<QuantVarLevelTag, uint64_t>;

/** True if n is a canonical quantified variable. This is Z3's is_var. */
inline bool isVar(TNode n)
{
  return n.getKind() == Kind::BOUND_VARIABLE
         && n.getAttribute(QuantVarLevelAttr()) != 0;
}

/** The de Bruijn level of a canonical quantified variable. */
inline uint32_t varIndex(TNode n)
{
  Assert(isVar(n));
  return static_cast<uint32_t>(n.getAttribute(QuantVarLevelAttr()) - 1);
}

/** True if n is the constant true. */
inline bool isTrueNode(TNode n)
{
  return n.getKind() == Kind::CONST_BOOLEAN && n.getConst<bool>();
}

/** True if n is the constant false. */
inline bool isFalseNode(TNode n)
{
  return n.getKind() == Kind::CONST_BOOLEAN && !n.getConst<bool>();
}

/** True if n is a quantifier. This is Z3's is_quantifier. */
inline bool isQuantifier(TNode n)
{
  Kind k = n.getKind();
  return k == Kind::FORALL || k == Kind::EXISTS;
}

/**
 * True if n is a term the core may build an enode for: anything that is
 * neither a quantified variable nor a quantifier. Note that, as in Z3, leaves
 * count as nullary applications.
 */
inline bool isApp(TNode n) { return !isQuantifier(n) && !isVar(n); }

/**
 * Rewrites quantifiers into the canonical de Bruijn-level form the core and
 * the E-matching engine expect. See the comment at the top of this file.
 */
class QuantifierNormalizer
{
 public:
  /** The canonical variables and normalized nodes are made with nm. */
  QuantifierNormalizer(NodeManager* nm);

  /**
   * Return n with every quantifier subterm rewritten over canonical
   * quantified variables. Quantifiers that are identical up to renaming the
   * variables of FORALL and EXISTS are mapped to the same node.
   *
   * The variables of the other binders (e.g. LAMBDA, WITNESS) keep their
   * names, so quantifiers that differ in those are not identified. This only
   * loses sharing. They are not made canonical since isVar is to hold only for
   * the variables of quantifiers, which the core binds by matching.
   */
  Node normalize(TNode n);

  /** The canonical quantified variable for de Bruijn level idx and type tn. */
  Node mkVar(uint32_t idx, const TypeNode& tn);

 private:
  /**
   * Normalize n, which sits under depth enclosing canonical binders, under the
   * substitution subs mapping the bound variables of those binders to their
   * canonical replacements. The map visited memoizes the result for the
   * subterms in the scope of the innermost of those binders, where depth and
   * subs do not change, so that shared subterms are normalized once.
   */
  Node normalizeRec(TNode n,
                    uint32_t depth,
                    std::unordered_map<Node, Node>& subs,
                    std::unordered_map<TNode, Node>& visited);

  /** The node manager. */
  NodeManager* d_nm;
  /** Memoization of normalize, which is applied to whole assertions. */
  std::unordered_map<Node, Node> d_cache;
};

}  // namespace theory::quantifiers::eager
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__QUANTIFIERS__EAGER__QUANTIFIER_NORMALIZER_H */
