/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The Matching Abstract Machine: Z3's E-matching engine.
 *
 * Ported from Z3: src/smt/mam.cpp.
 * Z3 is Copyright (c) Microsoft Corporation and licensed under the MIT
 * License, see licenses/z3-LICENSE.
 *
 * Three data structures do the work:
 *
 * - A *code tree* per function symbol: patterns are compiled into instruction
 *   sequences that bind, compare and filter enodes, and patterns sharing a
 *   prefix share the instructions for it. The interpreter runs a tree against
 *   a candidate enode and yields every match it finds.
 * - *Label sets*: each equivalence class carries a 64-bit over-approximation
 *   of the function symbols occurring in it (`lbls`) and of those applied to
 *   it (`plbls`), so most candidates can be rejected by a bitwise test.
 * - The *inverted path index* (path trees): when two classes merge, it says
 *   which code trees could possibly fire, so that matching is incremental
 *   rather than rerun from scratch.
 *
 * Note on the binding convention. Z3 numbers quantified variables by de
 * Bruijn index, where index 0 is the *last* declared variable, and its YIELD
 * instruction reverses the registers to recover declaration order. This port
 * numbers them by de Bruijn *level*, which is already declaration order (see
 * quantifier_normalizer.h), so YIELD here does not reverse. In both cases
 * `bindings[i]` ends up being the binding of the i-th declared variable.
 */

#include "theory/quantifiers/eager/mam.h"

#include <cstring>
#include <unordered_set>
#include <vector>

#include "base/check.h"
#include "expr/node.h"
#include "theory/quantifiers/eager/egraph.h"
#include "theory/quantifiers/eager/enode.h"
#include "theory/quantifiers/eager/trail.h"
#include "util/hash.h"

namespace cvc5::internal {
namespace theory::quantifiers::eager {

namespace {

/**
 * A pointer with a tag in its low bits, or a small integer boxed with a tag,
 * so that the joints of the matching code stay one word wide (Z3's tptr.h).
 * Everything allocated here is at least four-byte aligned, which leaves the
 * low two bits free.
 */
class TaggedPtr
{
  /** The number of low bits that hold the tag. */
  static constexpr uintptr_t s_tagBits = 2;
  /** The mask of those bits. */
  static constexpr uintptr_t s_tagMask = (uintptr_t(1) << s_tagBits) - 1;

 public:
  /** The null pointer with tag 0. */
  TaggedPtr() : d_data(0) {}

  /** Tag a pointer. */
  template <typename T>
  [[maybe_unused]] static TaggedPtr tag(T* p, uintptr_t t)
  {
    Assert(t <= s_tagMask);
    Assert((reinterpret_cast<uintptr_t>(p) & s_tagMask) == 0)
        << "tagged pointer is not sufficiently aligned";
    TaggedPtr r;
    r.d_data = reinterpret_cast<uintptr_t>(p) | t;
    return r;
  }

  /** Box a small integer with a tag. */
  static TaggedPtr boxInt(uint32_t val, uintptr_t t)
  {
    Assert(t <= s_tagMask);
    TaggedPtr r;
    r.d_data = (static_cast<uintptr_t>(val) << s_tagBits) | t;
    return r;
  }

  /** The tag. */
  uintptr_t getTag() const { return d_data & s_tagMask; }

  /** The pointer, without its tag. */
  template <typename T>
  [[maybe_unused]] T* untag() const
  {
    return reinterpret_cast<T*>(d_data & ~s_tagMask);
  }

  /** The integer boxed by boxInt. */
  uint32_t unboxInt() const
  {
    return static_cast<uint32_t>(d_data >> s_tagBits);
  }

 private:
  /** The pointer or integer, with the tag in its low bits. */
  uintptr_t d_data;
};

// ---------------------------------------------------------------- auxiliary

/**
 * Maps a function symbol to a six-bit hash, which is the symbol's position in
 * the label sets carried by equivalence classes.
 */
class LabelHasher
{
 public:
  /** Hash the declarations by their dense ids in eg. */
  LabelHasher(EGraph& eg) : d_egraph(eg) {}

  /** The hash of lbl, below approxSetCapacity(). */
  uint8_t operator()(TNode lbl)
  {
    uint32_t lblId = d_egraph.getDeclId(lbl);
    if (lblId >= d_lbl2Hash.size())
    {
      d_lbl2Hash.resize(lblId + 1, -1);
    }
    if (d_lbl2Hash[lblId] == -1)
    {
      mkLblHash(lblId);
    }
    Assert(d_lbl2Hash[lblId] >= 0);
    return static_cast<uint8_t>(d_lbl2Hash[lblId]);
  }

 private:
  /** Compute the hash of the declaration with id lblId. */
  void mkLblHash(uint32_t lblId)
  {
    uint64_t h = fnv1a::fnv1a_64(lblId);
    d_lbl2Hash[lblId] = static_cast<int8_t>(h & (approxSetCapacity() - 1));
  }

  /** The E-graph, which gives the ids of the declarations. */
  EGraph& d_egraph;
  /** Cache: declaration id to hash, or -1 if it is not computed yet. */
  std::vector<int8_t> d_lbl2Hash;
};

// ------------------------------------------------------------- instructions

/** The instructions of the machine, each with the struct that holds it. */
enum Opcode
{
  /** Load the arguments of the candidate into registers 1, 2, ... (Instr) */
  INIT = 0,
  /** Try each application of a symbol in the class of a register (Bind) */
  BIND,
  /** Report a match (Yield) */
  YIELD,
  /** Test that two registers are in the same class (Compare) */
  COMPARE,
  /** Test that a register is in the class of a ground term (Check) */
  CHECK,
  /** Test the label set of the class of a register (Filter) */
  FILTER,
  /**
   * As FILTER, but the compiler makes it for ground terms, where FILTER is
   * for the other subterms of a pattern (Filter)
   */
  CFILTER,
  /** Set a backtrack point to an alternative (Choose) */
  CHOOSE,
  /** Do nothing: the head of the last alternative (Choose) */
  NOOP,
  /** Try the candidates for a further pattern of a multi-pattern (Cont) */
  CONTINUE,
  /** Load a ground term into a register (GetENodeInstr) */
  GET_ENODE,
  /** Look up an application whose arguments are in registers (GetCgr) */
  GET_CGR,
  /** Test that a register is equal to such an application (IsCgr) */
  IS_CGR
};

/**
 * The base of all instructions. An instruction is allocated in the trail stack
 * and is not destroyed, so it has no member whose destructor matters. Its
 * terms are TNodes, kept alive by the quantified formula of the pattern or, for
 * the operators of builtin kinds, by the node manager.
 */
struct Instr
{
  /** The kind of instruction, which gives the struct to cast to. */
  Opcode d_opcode;
  /** The next instruction, or null at the end of the code. */
  Instr* d_next = nullptr;
  /** Whether this is the root of a code tree. */
  bool isInit() const { return d_opcode == INIT; }
};

/** Test that the registers d_reg1 and d_reg2 are in the same class. */
struct Compare : public Instr
{
  uint32_t d_reg1;
  uint32_t d_reg2;
};

/** Test that register d_reg is in the class of the ground term d_enode. */
struct Check : public Instr
{
  uint32_t d_reg;
  ENode* d_enode;
};

/**
 * Test that the labels of the class of register d_reg may include one of
 * d_lblSet, for FILTER and CFILTER.
 */
struct Filter : public Instr
{
  uint32_t d_reg;
  ApproxSet d_lblSet;
};

/** Copy d_enode into register d_oreg. */
struct GetENodeInstr : public Instr
{
  uint32_t d_oreg;
  ENode* d_enode;
};

/** Go on with d_next, then backtrack to d_alt, for CHOOSE and NOOP. */
struct Choose : public Instr
{
  /** The next alternative, or null for NOOP. */
  Choose* d_alt;
};

/**
 * A depth-two joint, used by CONTINUE. A joint comes in three forms:
 *   1) a variable:       (f ... X ...)
 *   2) a ground term:    (f ... t ...)
 *   3) a depth-2 joint:  (f ... (g ... X ...) ...)
 * The third form stores g, the position of X, and the register holding X.
 * Z3 has no support for depth-three joints.
 */
struct Joint2
{
  /** the function symbol g */
  TNode d_decl;
  /** the position of the variable in the arguments of g */
  uint32_t d_argPos;
  /** the register that contains the variable */
  uint32_t d_reg;
};

/** The tags of the joint array of a CONTINUE instruction. */
enum JointTag
{
  NULL_TAG = 0,
  GROUND_TERM_TAG = 1,
  VAR_TAG = 2,
  NESTED_VAR_TAG = 3
};

/**
 * Match a further pattern of a multi-pattern, an application of d_label: load
 * the arguments of each candidate in turn into the registers from d_oreg.
 */
struct Cont : public Instr
{
  /** the function symbol of the pattern */
  TNode d_label;
  /** the number of arguments of the pattern */
  uint16_t d_numArgs;
  /** the first of the d_numArgs registers to load */
  uint32_t d_oreg;
  /** a singleton set containing d_label */
  ApproxSet d_lblSet;
  /**
   * An array of d_numArgs tagged words, each of which is either nothing
   * (NULL_TAG), a register holding a bound variable (VAR_TAG), an enode for a
   * ground term (GROUND_TERM_TAG), or a Joint2 (NESTED_VAR_TAG). It is stored
   * directly after this object.
   */
  TaggedPtr* jointsPtr()
  {
    return reinterpret_cast<TaggedPtr*>(reinterpret_cast<char*>(this)
                                        + sizeof(Cont));
  }
  const TaggedPtr* jointsPtr() const
  {
    return reinterpret_cast<const TaggedPtr*>(
        reinterpret_cast<const char*>(this) + sizeof(Cont));
  }
};

/**
 * Load the arguments of each application of d_label to d_numArgs arguments in
 * the class of register d_ireg in turn into the registers from d_oreg.
 */
struct Bind : public Instr
{
  TNode d_label;
  uint16_t d_numArgs;
  uint32_t d_ireg;
  uint32_t d_oreg;
};

/**
 * Load the relevant application of d_label to the registers in iregsPtr, up to
 * congruence, into register d_oreg, and fail if there is none.
 */
struct GetCgr : public Instr
{
  TNode d_label;
  /** a singleton set containing d_label */
  ApproxSet d_lblSet;
  uint16_t d_numArgs;
  /** whether d_label is commutative */
  bool d_commutative;
  uint32_t d_oreg;
  /** The d_numArgs input registers, stored directly after this object. */
  uint32_t* iregsPtr()
  {
    return reinterpret_cast<uint32_t*>(reinterpret_cast<char*>(this)
                                       + sizeof(GetCgr));
  }
  const uint32_t* iregsPtr() const
  {
    return reinterpret_cast<const uint32_t*>(reinterpret_cast<const char*>(this)
                                             + sizeof(GetCgr));
  }
};

/** Report a match of a pattern of d_qa. */
struct Yield : public Instr
{
  /** the quantified formula */
  TNode d_qa;
  /** the number of its variables */
  uint16_t d_numBindings;
  /**
   * The registers that hold the bindings of the variables, in declaration
   * order, stored directly after this object.
   */
  uint32_t* bindingsPtr()
  {
    return reinterpret_cast<uint32_t*>(reinterpret_cast<char*>(this)
                                       + sizeof(Yield));
  }
  const uint32_t* bindingsPtr() const
  {
    return reinterpret_cast<const uint32_t*>(reinterpret_cast<const char*>(this)
                                             + sizeof(Yield));
  }
};

/**
 * Test that the class of register d_ireg has an application of d_label to the
 * registers in iregsPtr, up to congruence.
 */
struct IsCgr : public Instr
{
  uint32_t d_ireg;
  TNode d_label;
  uint16_t d_numArgs;
  /** The d_numArgs input registers, stored directly after this object. */
  uint32_t* iregsPtr()
  {
    return reinterpret_cast<uint32_t*>(reinterpret_cast<char*>(this)
                                       + sizeof(IsCgr));
  }
  const uint32_t* iregsPtr() const
  {
    return reinterpret_cast<const uint32_t*>(reinterpret_cast<const char*>(this)
                                             + sizeof(IsCgr));
  }
};

// --------------------------------------------------------------- code tree

class Compiler;
class CodeTreeManager;

/**
 * The code that matches the patterns whose head is an application of one
 * function symbol, and the enodes it is to be run on.
 */
class CodeTree
{
 public:
  /**
   * A tree without code, for patterns headed by lbl with numArgs arguments.
   * See mkCodeTree, which also gives it its root.
   */
  CodeTree(TNode lbl, uint16_t numArgs, bool filterCandidates)
      : d_rootLbl(lbl),
        d_numArgs(numArgs),
        d_filterCandidates(filterCandidates),
        d_numRegs(numArgs + 1),
        d_numChoices(0),
        d_root(nullptr)
  {
  }

  /** The number of arguments of the enodes that can match. */
  uint32_t expectedNumArgs() const { return d_numArgs; }

  /** The number of registers that the code uses. */
  uint32_t getNumRegs() const { return d_numRegs; }

  /** The most backtrack points that can be open at once. */
  uint32_t getNumChoices() const { return d_numChoices; }

  /** The function symbol of the heads of the patterns. */
  TNode getRootLbl() const { return d_rootLbl; }

  /** Whether the candidates may repeat, and are to be matched once. */
  bool filterCandidates() const { return d_filterCandidates; }

  /** The first instruction, an INIT. */
  const Instr* getRoot() const { return d_root; }

  /** Add an enode to run the code on. */
  void addCandidate(ENode* n) { d_candidates.push_back(n); }

  /**
   * Drop the duplicate candidates once there are enough of them to be worth
   * the sweep. The threshold doubles so that the compression stays amortized.
   */
  void compressCandidates()
  {
    if (d_candidates.size() < d_candidateGcThreshold)
    {
      return;
    }
    std::unordered_set<ENode*> seen;
    size_t j = 0;
    for (ENode* n : d_candidates)
    {
      if (seen.insert(n).second)
      {
        d_candidates[j++] = n;
      }
    }
    d_candidates.resize(j);
    if (2 * d_candidates.size() > d_candidateGcThreshold)
    {
      d_candidateGcThreshold *= 2;
    }
  }

  /** Whether there are enodes to run the code on. */
  bool hasCandidates() const { return !d_candidates.empty(); }

  /** Remove all candidates. */
  void resetCandidates() { d_candidates.clear(); }

  /** The enodes to run the code on. */
  const ENodeVector& getCandidates() const { return d_candidates; }

 private:
  friend class Compiler;
  friend class CodeTreeManager;

  /** see getRootLbl */
  TNode d_rootLbl;
  /** needed to avoid matching an n-ary application of the wrong arity */
  uint32_t d_numArgs;
  /** see filterCandidates */
  bool d_filterCandidates;
  /** see getNumRegs */
  uint32_t d_numRegs;
  /** see getNumChoices */
  uint32_t d_numChoices;
  /** see getRoot */
  Instr* d_root;
  /** see getCandidates */
  ENodeVector d_candidates;
  /** the number of candidates from which compressCandidates does its sweep */
  size_t d_candidateGcThreshold = 10000;
};

// ------------------------------------------------------- code tree manager

/**
 * Makes code trees and their instructions, and records the changes to them on
 * the trail. The instructions and joints are allocated in the trail stack, so
 * they are released when the scope they were made in is popped.
 */
class CodeTreeManager
{
 public:
  /** Make a manager that allocates in s and hashes labels with h. */
  CodeTreeManager(LabelHasher& h, TrailStack& s)
      : d_lblHasher(h), d_trailStack(s)
  {
  }

  /**
   * Make a code tree with only its root. The caller owns the tree, and must
   * delete it when the current scope is popped, as its root is released then.
   */
  CodeTree* mkCodeTree(TNode lbl, uint16_t numArgs, bool filterCandidates)
  {
    CodeTree* r = new CodeTree(lbl, numArgs, filterCandidates);
    Assert(numArgs >= 1);
    r->d_root = mkInstr<Instr>(INIT, sizeof(Instr));
    return r;
  }

  /** A joint for the variable in register reg, at position pos of f. */
  Joint2* mkJoint2(TNode f, uint32_t pos, uint32_t reg)
  {
    Joint2* r = static_cast<Joint2*>(d_trailStack.allocate(sizeof(Joint2)));
    new (r) Joint2{f, pos, reg};
    return r;
  }

  /** See Compare. */
  Compare* mkCompare(uint32_t reg1, uint32_t reg2)
  {
    Compare* r = mkInstr<Compare>(COMPARE, sizeof(Compare));
    r->d_reg1 = reg1;
    r->d_reg2 = reg2;
    return r;
  }

  /** See Check. */
  Check* mkCheck(uint32_t reg, ENode* n)
  {
    Check* r = mkInstr<Check>(CHECK, sizeof(Check));
    r->d_reg = reg;
    r->d_enode = n;
    return r;
  }

  /** A filter, for op FILTER or CFILTER. */
  Filter* mkFilter(Opcode op, uint32_t reg, ApproxSet s)
  {
    Assert(op == FILTER || op == CFILTER);
    Filter* r = mkInstr<Filter>(op, sizeof(Filter));
    r->d_reg = reg;
    r->d_lblSet = s;
    return r;
  }

  /** See GetENodeInstr. */
  GetENodeInstr* mkGetENode(uint32_t reg, ENode* n)
  {
    GetENodeInstr* s = mkInstr<GetENodeInstr>(GET_ENODE, sizeof(GetENodeInstr));
    s->d_oreg = reg;
    s->d_enode = n;
    return s;
  }

  /** A CHOOSE with alternative alt. */
  Choose* mkChoose(Choose* alt)
  {
    Choose* r = mkInstr<Choose>(CHOOSE, sizeof(Choose));
    r->d_alt = alt;
    return r;
  }

  /** A NOOP, which ends a list of alternatives. */
  Choose* mkNoop()
  {
    Choose* r = mkInstr<Choose>(NOOP, sizeof(Choose));
    r->d_alt = nullptr;
    return r;
  }

  /** See Bind. */
  Bind* mkBind(TNode lbl, uint16_t numArgs, uint32_t ireg, uint32_t oreg)
  {
    Assert(numArgs >= 1);
    Bind* r = mkInstr<Bind>(BIND, sizeof(Bind));
    r->d_label = lbl;
    r->d_numArgs = numArgs;
    r->d_ireg = ireg;
    r->d_oreg = oreg;
    return r;
  }

  /** See GetCgr; iregs are its numArgs input registers. */
  GetCgr* mkGetCgr(TNode lbl,
                   bool commutative,
                   uint32_t oreg,
                   uint16_t numArgs,
                   const uint32_t* iregs)
  {
    Assert(numArgs >= 1);
    GetCgr* r =
        mkInstr<GetCgr>(GET_CGR, sizeof(GetCgr) + numArgs * sizeof(uint32_t));
    r->d_label = lbl;
    r->d_lblSet.insert(d_lblHasher(lbl));
    r->d_commutative = commutative;
    r->d_oreg = oreg;
    r->d_numArgs = numArgs;
    std::memcpy(r->iregsPtr(), iregs, sizeof(uint32_t) * numArgs);
    return r;
  }

  /** See IsCgr; iregs are its numArgs input registers. */
  IsCgr* mkIsCgr(TNode lbl,
                 uint32_t ireg,
                 uint16_t numArgs,
                 const uint32_t* iregs)
  {
    Assert(numArgs >= 1);
    IsCgr* r =
        mkInstr<IsCgr>(IS_CGR, sizeof(IsCgr) + numArgs * sizeof(uint32_t));
    r->d_label = lbl;
    r->d_ireg = ireg;
    r->d_numArgs = numArgs;
    std::memcpy(r->iregsPtr(), iregs, sizeof(uint32_t) * numArgs);
    return r;
  }

  /** See Yield; bindings are its numBindings registers. */
  Yield* mkYield(TNode qa, uint16_t numBindings, const uint32_t* bindings)
  {
    Assert(numBindings >= 1);
    Yield* y =
        mkInstr<Yield>(YIELD, sizeof(Yield) + numBindings * sizeof(uint32_t));
    y->d_qa = qa;
    y->d_numBindings = numBindings;
    std::memcpy(y->bindingsPtr(), bindings, sizeof(uint32_t) * numBindings);
    return y;
  }

  /** See Cont; s is its label set and joints its numArgs joints. */
  Cont* mkCont(TNode lbl,
               uint16_t numArgs,
               uint32_t oreg,
               const ApproxSet& s,
               const TaggedPtr* joints)
  {
    Assert(numArgs >= 1);
    Cont* r =
        mkInstr<Cont>(CONTINUE, sizeof(Cont) + numArgs * sizeof(TaggedPtr));
    r->d_label = lbl;
    r->d_numArgs = numArgs;
    r->d_oreg = oreg;
    r->d_lblSet = s;
    std::memcpy(r->jointsPtr(), joints, numArgs * sizeof(TaggedPtr));
    return r;
  }

  /** Set the next instruction of instr, until the scope is popped. */
  void setNext(Instr* instr, Instr* newNext)
  {
    d_trailStack.push(ValueTrail<Instr*>(instr->d_next));
    instr->d_next = newNext;
  }

  /** Restore the number of registers of tree when the scope is popped. */
  void saveNumRegs(CodeTree* tree)
  {
    d_trailStack.push(ValueTrail<uint32_t>(tree->d_numRegs));
  }

  /** Restore the number of choices of tree when the scope is popped. */
  void saveNumChoices(CodeTree* tree)
  {
    d_trailStack.push(ValueTrail<uint32_t>(tree->d_numChoices));
  }

  /** Add the label hash h to instr, until the scope is popped. */
  void insertNewLblHash(Filter* instr, uint32_t h)
  {
    d_trailStack.push(ValueTrail<ApproxSet>(instr->d_lblSet));
    instr->d_lblSet.insert(h);
  }

 private:
  /**
   * Allocate an instruction of size bytes, which is more than sizeof(OP) if
   * an array is stored after it.
   */
  template <typename OP>
  OP* mkInstr(Opcode op, size_t size)
  {
    void* mem = d_trailStack.allocate(size);
    OP* r = new (mem) OP;
    r->d_opcode = op;
    r->d_next = nullptr;
    return r;
  }

  /** Hashes the labels of the instructions. */
  LabelHasher& d_lblHasher;
  /** Holds the instructions, and the trail of the changes to them. */
  TrailStack& d_trailStack;
};

}  // namespace

}  // namespace theory::quantifiers::eager
}  // namespace cvc5::internal
