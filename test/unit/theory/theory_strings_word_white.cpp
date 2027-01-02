/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Unit tests for the strings word utilities
 */

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <memory>
#include <string>
#include <vector>

#include "expr/node.h"
#include "expr/sequence.h"
#include "test_node.h"
#include "theory/strings/word.h"
#include "util/rational.h"
#include "util/string.h"

namespace cvc5::internal {

using namespace theory;
using namespace theory::strings;

namespace test {

class TestTheoryWhiteStringsWord : public TestNode
{
};

TEST_F(TestTheoryWhiteStringsWord, strings)
{
  Node empty = d_nodeManager->mkConst(String(""));
  Node a = d_nodeManager->mkConst(String("a"));
  Node b = d_nodeManager->mkConst(String("b"));
  Node aa = d_nodeManager->mkConst(String("aa"));
  Node aab = d_nodeManager->mkConst(String("aab"));
  Node aaaaa = d_nodeManager->mkConst(String("aaaaa"));
  Node abc = d_nodeManager->mkConst(String("abc"));
  Node bbc = d_nodeManager->mkConst(String("bbc"));
  Node cac = d_nodeManager->mkConst(String("cac"));
  Node abca = d_nodeManager->mkConst(String("abca"));
  Node abcd = d_nodeManager->mkConst(String("abcd"));
  Node cd = d_nodeManager->mkConst(String("cd"));

  TypeNode stringType = d_nodeManager->stringType();
  ASSERT_TRUE(Word::mkEmptyWord(stringType) == empty);

  std::vector<Node> vec;
  vec.push_back(abc);
  Node abcMk = Word::mkWordFlatten(vec);
  ASSERT_EQ(abc, abcMk);
  vec.push_back(a);
  Node abcaMk = Word::mkWordFlatten(vec);
  ASSERT_EQ(abca, abcaMk);

  ASSERT_TRUE(Word::getLength(empty) == 0);
  ASSERT_TRUE(Word::getLength(aaaaa) == 5);

  ASSERT_TRUE(Word::isEmpty(empty));
  ASSERT_FALSE(Word::isEmpty(a));

  ASSERT_TRUE(Word::find(empty, empty) == 0);
  ASSERT_TRUE(Word::find(a, empty) == 0);
  ASSERT_TRUE(Word::find(empty, empty, 1) == std::string::npos);
  ASSERT_TRUE(Word::find(cac, a, 0) == 1);
  ASSERT_TRUE(Word::find(cac, abc) == std::string::npos);

  ASSERT_TRUE(Word::rfind(aaaaa, empty) == 0);
  ASSERT_TRUE(Word::rfind(aaaaa, a) == 0);
  ASSERT_TRUE(Word::rfind(abca, abc, 1) == 1);

  ASSERT_TRUE(Word::hasPrefix(empty, empty));
  ASSERT_TRUE(Word::hasPrefix(a, empty));
  ASSERT_TRUE(Word::hasPrefix(aaaaa, a));
  ASSERT_FALSE(Word::hasPrefix(abca, b));
  ASSERT_FALSE(Word::hasPrefix(empty, a));

  ASSERT_TRUE(Word::hasSuffix(empty, empty));
  ASSERT_TRUE(Word::hasSuffix(a, empty));
  ASSERT_TRUE(Word::hasSuffix(a, a));
  ASSERT_FALSE(Word::hasSuffix(abca, b));
  ASSERT_FALSE(Word::hasSuffix(empty, abc));

  ASSERT_EQ(bbc, Word::replace(abc, a, b));
  ASSERT_EQ(aaaaa, Word::replace(aaaaa, b, a));
  ASSERT_EQ(aa, Word::replace(a, empty, a));

  ASSERT_EQ(empty, Word::substr(a, 1));
  ASSERT_EQ(empty, Word::substr(empty, 0));
  ASSERT_EQ(a, Word::substr(abca, 3));

  ASSERT_EQ(a, Word::substr(abc, 0, 1));
  ASSERT_EQ(aa, Word::substr(aaaaa, 3, 2));

  ASSERT_EQ(a, Word::prefix(a, 1));
  ASSERT_EQ(empty, Word::prefix(empty, 0));
  ASSERT_EQ(a, Word::prefix(aaaaa, 1));

  ASSERT_EQ(a, Word::suffix(a, 1));
  ASSERT_EQ(empty, Word::suffix(empty, 0));
  ASSERT_EQ(aa, Word::suffix(aaaaa, 2));

  ASSERT_TRUE(Word::hasBidirectionalOverlap(abc, empty));
  ASSERT_FALSE(Word::hasBidirectionalOverlap(cac, aa));
  ASSERT_TRUE(Word::hasBidirectionalOverlap(cac, abc));
  ASSERT_FALSE(Word::hasBidirectionalOverlap(cac, b));
  ASSERT_TRUE(Word::hasBidirectionalOverlap(cac, a));
  ASSERT_TRUE(Word::hasBidirectionalOverlap(abca, a));

  ASSERT_TRUE(Word::overlap(abc, empty) == 0);
  ASSERT_TRUE(Word::overlap(aaaaa, abc) == 1);
  ASSERT_TRUE(Word::overlap(cac, abc) == 0);
  ASSERT_TRUE(Word::overlap(empty, abc) == 0);
  ASSERT_TRUE(Word::overlap(aaaaa, aa) == 2);

  ASSERT_TRUE(Word::roverlap(abc, empty) == 0);
  ASSERT_TRUE(Word::roverlap(aaaaa, abc) == 0);
  ASSERT_TRUE(Word::roverlap(cac, abc) == 1);
  ASSERT_TRUE(Word::roverlap(empty, abc) == 0);
  ASSERT_TRUE(Word::roverlap(aaaaa, aa) == 2);

  ASSERT_FALSE(Word::hasOverlap(empty, empty, false));
  ASSERT_FALSE(Word::hasOverlap(empty, a, false));
  ASSERT_TRUE(Word::hasOverlap(abc, empty, false));
  ASSERT_FALSE(Word::hasOverlap(abc, aa, false));
  ASSERT_TRUE(Word::hasOverlap(abc, cd, false));
  ASSERT_TRUE(Word::hasOverlap(abc, b, false));
  ASSERT_TRUE(Word::hasOverlap(abc, abcd, false));
  ASSERT_FALSE(Word::hasOverlap(abc, aab, false));

  ASSERT_FALSE(Word::hasOverlap(empty, empty, true));
  ASSERT_FALSE(Word::hasOverlap(empty, a, true));
  ASSERT_TRUE(Word::hasOverlap(abc, empty, true));
  ASSERT_TRUE(Word::hasOverlap(abc, aa, true));
  ASSERT_FALSE(Word::hasOverlap(abc, cd, true));
  ASSERT_TRUE(Word::hasOverlap(abc, b, true));
  ASSERT_FALSE(Word::hasOverlap(abc, abcd, true));
  ASSERT_TRUE(Word::hasOverlap(abc, aab, true));
}

TEST_F(TestTheoryWhiteStringsWord, findLongPatterns)
{
  // Patterns longer than 16 characters are searched with Knuth-Morris-Pratt.
  auto rep = [](const std::string& s, size_t n) {
    std::string r;
    for (size_t i = 0; i < n; i++)
    {
      r += s;
    }
    return r;
  };

  // The worst case of std::search: looking for a^m b in a^n.
  String an(rep("a", 2000));
  String amb(rep("a", 100) + "b");
  ASSERT_EQ(an.find(amb), std::string::npos);
  ASSERT_EQ(an.rfind(amb), std::string::npos);
  String anb(rep("a", 2000) + "b");
  ASSERT_EQ(anb.find(amb), 1900u);
  ASSERT_EQ(anb.rfind(amb), 0u);

  // A mismatch after a partial match must continue from the longest border.
  ASSERT_EQ(String(rep("a", 17) + "b").find(String(rep("a", 16) + "b")), 1u);
  ASSERT_EQ(String(rep("abc", 7) + "abd").find(String(rep("abc", 5) + "abd")),
            6u);

  // Overlapping occurrences.
  String a20(rep("a", 20));
  String a17(rep("a", 17));
  ASSERT_EQ(a20.find(a17), 0u);
  ASSERT_EQ(a20.find(a17, 3), 3u);
  ASSERT_EQ(a20.find(a17, 4), std::string::npos);
  ASSERT_EQ(a20.rfind(a17), 0u);
  ASSERT_EQ(a20.rfind(a17, 3), 3u);

  // Two occurrences, with start offsets. For rfind, the result and the start
  // offset count from the end of the string.
  String q("abcdefghijklmnopq");
  String qq("abcdefghijklmnopq-abcdefghijklmnopq");
  ASSERT_EQ(qq.find(q), 0u);
  ASSERT_EQ(qq.find(q, 1), 18u);
  ASSERT_EQ(qq.find(q, 18), 18u);
  ASSERT_EQ(qq.find(q, 19), std::string::npos);
  ASSERT_EQ(qq.rfind(q), 0u);
  ASSERT_EQ(qq.rfind(q, 1), 18u);
  ASSERT_EQ(qq.rfind(q, 18), 18u);
  ASSERT_EQ(qq.rfind(q, 19), std::string::npos);
  ASSERT_EQ(q.find(qq), std::string::npos);
}

TEST_F(TestTheoryWhiteStringsWord, overlapMatchesNaiveDefinition)
{
  auto naiveOverlap = [](const std::vector<unsigned>& a,
                         const std::vector<unsigned>& b) {
    size_t k = std::min(a.size(), b.size());
    for (size_t i = k; i > 0; --i)
    {
      bool eq = true;
      for (size_t j = 0; j < i; ++j)
      {
        if (a[a.size() - i + j] != b[j])
        {
          eq = false;
          break;
        }
      }
      if (eq)
      {
        return i;
      }
    }
    return size_t{0};
  };

  auto checkPair = [&](const std::vector<unsigned>& a,
                       const std::vector<unsigned>& b) {
    String sa(a);
    String sb(b);
    Node na = d_nodeManager->mkConst(sa);
    Node nb = d_nodeManager->mkConst(sb);
    size_t expOv = naiveOverlap(a, b);
    size_t expRov = naiveOverlap(b, a);
    ASSERT_EQ(sa.overlap(sb), expOv);
    ASSERT_EQ(sa.roverlap(sb), expRov);
    ASSERT_EQ(Word::overlap(na, nb), expOv);
    ASSERT_EQ(Word::roverlap(na, nb), expRov);
  };

  // Exhaustively check all pairs of short binary strings (lengths 0..4).
  std::vector<std::vector<unsigned>> shortStrs;
  shortStrs.push_back({});
  for (size_t len = 1; len <= 4; ++len)
  {
    size_t count = size_t{1} << len;
    for (size_t mask = 0; mask < count; ++mask)
    {
      std::vector<unsigned> v(len);
      for (size_t bit = 0; bit < len; ++bit)
      {
        v[bit] = (mask >> bit) & 1u;
      }
      shortStrs.push_back(v);
    }
  }
  for (const auto& a : shortStrs)
  {
    for (const auto& b : shortStrs)
    {
      checkPair(a, b);
    }
  }

  // Deterministic pseudo-random 3-letter strings crossing the 64-char stack
  // buffer boundary (lengths up to 140) plus adversarial periodic patterns.
  uint64_t state = 0x123456789abcdef0ULL;
  auto nextRand = [&]() {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<unsigned>((state >> 33) % 3);
  };
  for (size_t trial = 0; trial < 200; ++trial)
  {
    size_t la = (trial * 7) % 140;
    size_t lb = (trial * 11 + 3) % 140;
    std::vector<unsigned> a(la), b(lb);
    for (size_t i = 0; i < la; ++i)
    {
      a[i] = (trial % 5 == 0) ? (i % 2 == 0 ? 'a' : 'b') : ('a' + nextRand());
    }
    for (size_t i = 0; i < lb; ++i)
    {
      b[i] = (trial % 5 == 0) ? (i % 2 == 0 ? 'a' : 'b') : ('a' + nextRand());
    }
    // Force partial-border matches at various positions.
    if (trial % 3 == 0 && la >= 70 && lb >= 70)
    {
      for (size_t i = 0; i < 68; ++i)
      {
        a[la - 68 + i] = 'a';
        b[i] = 'a';
      }
      a[la - 1] = 'b';
      b[67] = 'c';
    }
    checkPair(a, b);
  }
}

TEST_F(TestTheoryWhiteStringsWord, sequenceKmpOverlapAndSearch)
{
  TypeNode intType = d_nodeManager->integerType();
  TypeNode seqType = d_nodeManager->mkSequenceType(intType);

  auto mkSeq = [&](const std::vector<int64_t>& vals) {
    std::vector<Node> elems;
    elems.reserve(vals.size());
    for (int64_t v : vals)
    {
      elems.push_back(d_nodeManager->mkConstInt(Rational(v)));
    }
    Sequence s(seqType, elems);
    return std::make_pair(s, d_nodeManager->mkConst(s));
  };

  auto naiveSeqOverlap = [](const std::vector<Node>& a,
                            const std::vector<Node>& b) {
    size_t k = std::min(a.size(), b.size());
    for (size_t i = k; i > 0; --i)
    {
      bool eq = true;
      for (size_t j = 0; j < i; ++j)
      {
        if (a[a.size() - i + j] != b[j])
        {
          eq = false;
          break;
        }
      }
      if (eq)
      {
        return i;
      }
    }
    return size_t{0};
  };

  // Empty and short edge cases.
  auto [sEmpty, nEmpty] = mkSeq({});
  auto [s1, n1] = mkSeq({1});
  auto [s12, n12] = mkSeq({1, 2});
  auto [s21, n21] = mkSeq({2, 1});
  ASSERT_EQ(Word::overlap(nEmpty, nEmpty), 0u);
  ASSERT_EQ(Word::overlap(n1, nEmpty), 0u);
  ASSERT_EQ(Word::overlap(nEmpty, n1), 0u);
  ASSERT_EQ(Word::overlap(n1, n1), 1u);
  ASSERT_EQ(Word::overlap(n12, n21), 1u);
  ASSERT_EQ(Word::roverlap(n12, n21), 1u);
  ASSERT_EQ(Word::overlap(n12, n12), 2u);

  // Adversarial find/rfind and overlap/roverlap crossing 16- and 64-char
  // thresholds on sequences.
  std::vector<int64_t> vA500(500, 1);
  std::vector<int64_t> vPat80(80, 1);
  vPat80.push_back(2);
  std::vector<int64_t> vEndMatch = vA500;
  vEndMatch.push_back(2);
  std::vector<int64_t> vNoMatch = vA500;
  vNoMatch.push_back(3);

  auto [sA500, nA500] = mkSeq(vA500);
  auto [sPat80, nPat80] = mkSeq(vPat80);
  auto [sEndMatch, nEndMatch] = mkSeq(vEndMatch);
  auto [sNoMatch, nNoMatch] = mkSeq(vNoMatch);

  ASSERT_EQ(sA500.find(sPat80), std::string::npos);
  ASSERT_EQ(sA500.rfind(sPat80), std::string::npos);
  ASSERT_EQ(sEndMatch.find(sPat80), 420u);
  ASSERT_EQ(sEndMatch.rfind(sPat80), 0u);
  ASSERT_EQ(sEndMatch.find(sPat80, 421), std::string::npos);
  ASSERT_EQ(sNoMatch.find(sPat80), std::string::npos);
  ASSERT_EQ(Word::find(nEndMatch, nPat80), 420u);
  ASSERT_EQ(Word::rfind(nEndMatch, nPat80), 0u);

  // Periodic partial-border overlap on sequences (> 64 elements).
  std::vector<int64_t> vLeft = {2};
  vLeft.insert(vLeft.end(), 89, 1);
  std::vector<int64_t> vRight(90, 1);
  vRight.push_back(3);
  std::vector<int64_t> vRevOverlap(75, 1);
  vRevOverlap.push_back(2);
  vRevOverlap.insert(vRevOverlap.end(), 89, 1);
  auto [sLeft, nLeft] = mkSeq(vLeft);
  auto [sRight, nRight] = mkSeq(vRight);
  auto [sRevOv, nRevOv] = mkSeq(vRevOverlap);
  ASSERT_EQ(Word::overlap(nLeft, nRight),
            naiveSeqOverlap(sLeft.getVec(), sRight.getVec()));
  ASSERT_EQ(Word::overlap(nLeft, nRight), 89u);
  ASSERT_EQ(Word::roverlap(nLeft, nRevOv),
            naiveSeqOverlap(sRevOv.getVec(), sLeft.getVec()));
  ASSERT_EQ(Word::roverlap(nLeft, nRevOv), 90u);

  // Non-periodic overlap check with asymmetric lengths.
  std::vector<int64_t> vAbba = {1, 2, 2, 1};
  std::vector<int64_t> vBaab = {2, 1, 1, 2};
  auto [sAbba, nAbba] = mkSeq(vAbba);
  auto [sBaab, nBaab] = mkSeq(vBaab);
  ASSERT_EQ(Word::overlap(nAbba, nBaab), 2u);
  ASSERT_EQ(Word::roverlap(nAbba, nBaab), 2u);
}
}  // namespace test
}  // namespace cvc5::internal
