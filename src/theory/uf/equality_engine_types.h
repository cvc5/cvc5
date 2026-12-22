/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * [[ Add one-line brief description here ]]
 *
 * [[ Add lengthier description here ]]
 * \todo document this file
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__UF__EQUALITY_ENGINE_TYPES_H
#define CVC5__THEORY__UF__EQUALITY_ENGINE_TYPES_H

#include <ostream>

#include "expr/node.h"
#include "util/hash.h"

namespace cvc5::internal {
namespace theory {
namespace eq {

/** Default type for the size of the sizes (size_t replacement) */
typedef uint32_t DefaultSizeType;

/** Id of the node */
typedef DefaultSizeType EqualityNodeId;

/** Id of the use list */
typedef DefaultSizeType UseListNodeId;

/** The trigger ids */
typedef DefaultSizeType TriggerId;

/** The equality edge ids */
typedef DefaultSizeType EqualityEdgeId;

/** The null node */
static const EqualityNodeId null_id = (EqualityNodeId)(-1);

/** The null use list node */
static const EqualityNodeId null_uselist_id = (EqualityNodeId)(-1);

/** The null trigger */
static const TriggerId null_trigger = (TriggerId)(-1);

/** The null edge id */
static const EqualityEdgeId null_edge = (EqualityEdgeId)(-1);

/**
 * A reason for a merge. Either an equality x = y, a merge of two
 * function applications f(x1, x2), f(y1, y2) due to congruence,
 * or a merge of an equality to false due to both sides being
 * (different) constants.
 */
enum MergeReasonType
{
  /** Terms were merged due to congruence */
  MERGED_THROUGH_CONGRUENCE,
  /** Terms were merged due to an assumption */
  MERGED_THROUGH_EQUALITY,
  /** Terms were merged due to reflexivity */
  MERGED_THROUGH_REFLEXIVITY,
  /** Terms were merged due to theory reasoning */
  MERGED_THROUGH_CONSTANTS,
  /** Terms were merged due to transitivity */
  MERGED_THROUGH_TRANS,
};

inline std::ostream& operator<<(std::ostream& out, MergeReasonType reason)
{
  switch (reason)
  {
    case MERGED_THROUGH_CONGRUENCE: out << "congruence"; break;
    case MERGED_THROUGH_EQUALITY: out << "pure equality"; break;
    case MERGED_THROUGH_REFLEXIVITY: out << "reflexivity"; break;
    case MERGED_THROUGH_CONSTANTS: out << "theory constants"; break;
    case MERGED_THROUGH_TRANS: out << "transitivity"; break;
    default: out << "[theory]"; break;
  }
  return out;
}

/**
 * A candidate for merging two equivalence classes, with the necessary
 * additional information.
 */
struct MergeCandidate
{
  EqualityNodeId d_t1Id, d_t2Id;
  unsigned d_type;
  TNode d_reason;
  MergeCandidate(EqualityNodeId x,
                 EqualityNodeId y,
                 unsigned type,
                 TNode reason)
      : d_t1Id(x), d_t2Id(y), d_type(type), d_reason(reason)
  {
  }
};

/**
 * Just an index into the reasons array, and the number of merges to consume.
 */
struct DisequalityReasonRef
{
  DefaultSizeType d_mergesStart;
  DefaultSizeType d_mergesEnd;
  DisequalityReasonRef(DefaultSizeType mergesStart = 0,
                       DefaultSizeType mergesEnd = 0)
      : d_mergesStart(mergesStart), d_mergesEnd(mergesEnd)
  {
  }
};

/**
 * We maintain uselist where a node appears in, and this is the node
 * of such a list.
 */
class UseListNode
{
 private:
  /** The id of the application node where this representative is at */
  EqualityNodeId d_applicationId;

  /** The next one in the class */
  UseListNodeId d_nextUseListNodeId;

 public:
  /**
   * Creates a new node, which is in a list of it's own.
   */
  UseListNode(EqualityNodeId nodeId = null_id,
              UseListNodeId nextId = null_uselist_id)
      : d_applicationId(nodeId), d_nextUseListNodeId(nextId)
  {
  }

  /**
   * Returns the next node in the circular list.
   */
  UseListNodeId getNext() const { return d_nextUseListNodeId; }

  /**
   * Returns the id of the function application.
   */
  EqualityNodeId getApplicationId() const { return d_applicationId; }
};

/**
 * Main class for representing nodes in the equivalence class. The
 * nodes are a circular list, with the representative carrying the
 * size. Each individual node carries with itself the uselist of
 * function applications it appears in and the list of asserted
 * disequalities it belongs to. In order to get these lists one must
 * traverse the entire class and pick up all the individual lists.
 */
class EqualityNode
{
 private:
  /** The size of this equivalence class (if it's a representative) */
  DefaultSizeType d_size;

  /** The id (in the eq-manager) of the representative equality node */
  EqualityNodeId d_findId;

  /** The next equality node in this class */
  EqualityNodeId d_nextId;

  /** The use list of this node */
  UseListNodeId d_useList;

 public:
  /**
   * Creates a new node, which is in a list of it's own.
   */
  EqualityNode(EqualityNodeId nodeId = null_id)
      : d_size(1),
        d_findId(nodeId),
        d_nextId(nodeId),
        d_useList(null_uselist_id)
  {
  }

  /**
   * Returns the requested uselist.
   */
  UseListNodeId getUseList() const { return d_useList; }

  /**
   * Returns the next node in the class circular list.
   */
  EqualityNodeId getNext() const { return d_nextId; }

  /**
   * Returns the size of this equivalence class (only valid if this is the
   * representative).
   */
  DefaultSizeType getSize() const { return d_size; }

  /**
   * Merges the two lists. If add size is true the size of this node is
   * increased by the size of the other node, otherwise the size is decreased by
   * the size of the other node.
   */
  template <bool addSize>
  void merge(EqualityNode& other)
  {
    EqualityNodeId tmp = d_nextId;
    d_nextId = other.d_nextId;
    other.d_nextId = tmp;
    if (addSize)
    {
      d_size += other.d_size;
    }
    else
    {
      d_size -= other.d_size;
    }
  }

  /**
   * Returns the class representative.
   */
  EqualityNodeId getFind() const { return d_findId; }

  /**
   * Set the class representative.
   */
  void setFind(EqualityNodeId findId) { d_findId = findId; }

  /**
   * Note that this node is used in a function application funId, or
   * a negatively asserted equality (dis-equality) with funId.
   */
  template <typename memory_class>
  void usedIn(EqualityNodeId funId, memory_class& memory)
  {
    UseListNodeId newUseId = memory.size();
    memory.push_back(UseListNode(funId, d_useList));
    d_useList = newUseId;
  }

  /**
   * For backtracking: remove the first element from the uselist and pop the
   * memory.
   */
  template <typename memory_class>
  void removeTopFromUseList(memory_class& memory)
  {
    Assert((int)d_useList == (int)memory.size() - 1);
    d_useList = memory.back().getNext();
    memory.pop_back();
  }
};

/** A pair of ids */
typedef std::pair<EqualityNodeId, EqualityNodeId> EqualityPair;
using EqualityPairHashFunction =
    PairHashFunction<EqualityNodeId, EqualityNodeId>;

enum FunctionApplicationType
{
  /** This application is an equality a = b */
  APP_EQUALITY,
  /** This is an uninterpreted application f(t1, ...., tn) */
  APP_UNINTERPRETED,
  /** This is an interpreted application f(t1, ..., tn) */
  APP_INTERPRETED,
  /**
   * This is a proper prefix f(t1, ..., ti), i < n, of an uninterpreted
   * application f(t1, ..., tn).
   *
   * Prefixes are distinguished from (full) applications since f may be n-ary,
   * in which case f(t1, ..., ti) may also be a term. The two must not be merged
   * by congruence: the term may be equal to an application g(s1, ..., sj) of
   * another n-ary function, from which we would unsoundly conclude e.g. that
   * f(t1, ..., ti, t) = g(s1, ..., sj, t).
   */
  APP_PREFIX_UNINTERPRETED,
  /** Same as above, for interpreted applications */
  APP_PREFIX_INTERPRETED
};

/**
 * Represents the function APPLY a b. If isEquality is true then it
 * represents the predicate (a = b). Note that since one can not
 * construct the equality over function terms, the equality and hash
 * function below are still well defined.
 */
struct FunctionApplication
{
  /** Type of application */
  FunctionApplicationType d_type;
  /** The actual application elements */
  EqualityNodeId d_a, d_b;

  /** Construct an application */
  FunctionApplication(FunctionApplicationType type = APP_EQUALITY,
                      EqualityNodeId a = null_id,
                      EqualityNodeId b = null_id)
      : d_type(type), d_a(a), d_b(b)
  {
  }

  /** Equality of two applications */
  bool operator==(const FunctionApplication& other) const
  {
    return d_type == other.d_type && d_a == other.d_a && d_b == other.d_b;
  }

  /** Is this a null application */
  bool isNull() const { return d_a == null_id || d_b == null_id; }

  /** Is this an equality */
  bool isEquality() const { return d_type == APP_EQUALITY; }

  /** Is this (a prefix of) an interpreted application (equality is special,
   * i.e. not interpreted) */
  bool isInterpreted() const
  {
    return d_type == APP_INTERPRETED || d_type == APP_PREFIX_INTERPRETED;
  }
};

struct FunctionApplicationHashFunction
{
  size_t operator()(const FunctionApplication& app) const
  {
    size_t hash = 0;
    hash = 0x9e3779b9 + app.d_a;
    hash ^= 0x9e3779b9 + app.d_b + (hash << 6) + (hash >> 2);
    return hash;
  }
};

/**
 * At time of addition a function application can already normalize to
 * something, so we keep both the original, and the normalized version.
 */
struct FunctionApplicationPair
{
  FunctionApplication d_original;
  FunctionApplication d_normalized;
  FunctionApplicationPair() {}
  FunctionApplicationPair(const FunctionApplication& original,
                          const FunctionApplication& normalized)
      : d_original(original), d_normalized(normalized)
  {
  }
  bool isNull() const { return d_original.isNull(); }
};

/**
 * Information about the added triggers.
 */
struct TriggerInfo
{
  /** The trigger itself */
  Node d_trigger;
  /** Polarity of the trigger */
  bool d_polarity;
  TriggerInfo() : d_polarity(false) {}
  TriggerInfo(Node trigger, bool polarity)
      : d_trigger(trigger), d_polarity(polarity)
  {
  }
};

}  // namespace eq
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__UF__EQUALITY_ENGINE_TYPES_H */
