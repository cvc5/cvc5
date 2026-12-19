/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Check regular invariants of unmatched word suffixes.
 */
#include "theory/strings/word_map.h"

#include <algorithm>
#include <set>

#include "util/string.h"

namespace cvc5::internal::theory::strings::word_map {
namespace {

// Bound the alphabet, composition depth and all intermediate images. These
// are limits on the work of the check, not on the length of a solution.
constexpr size_t kMaxBlocks = 16;
constexpr size_t kMaxDepth = 16;
constexpr size_t kMaxLength = 64;
// Apply a validated map inside out: later substitutions also affect
// characters introduced by earlier ones.
bool mapBlock(TNode term, TNode x, Word& block)
{
  if (term == x)
  {
    return true;
  }
  if (!mapBlock(term[0], x, block))
  {
    return false;
  }
  char32_t letter = term[1].getConst<String>().front();
  Word replacement = term[2].getConst<String>().toU32String();
  Word out;
  for (char32_t c : block)
  {
    if (c == letter)
    {
      out += replacement;
    }
    else
    {
      out += c;
    }
    if (out.size() > kMaxLength)
    {
      return false;
    }
  }
  block.swap(out);
  return true;
}

constexpr unsigned kStates = 512;
constexpr unsigned kPairs = 8192;
constexpr char32_t kStart = U'A';
}  // namespace
TNode input(TNode t)
{
  if (!t.getType().isString())
  {
    return Node::null();
  }
  size_t depth = 0;
  while (t.getKind() == Kind::STRING_REPLACE_ALL)
  {
    if (++depth > kMaxDepth || !t[1].isConst() || !t[2].isConst()
        || t[1].getConst<String>().size() != 1
        || t[2].getConst<String>().size() > kMaxLength)
    {
      return Node::null();
    }
    t = t[0];
  }
  return t;
}

static bool extract(TNode membership, TNode eq, Tiles& images, Word& pivot)
{
  if (membership.getKind() != Kind::STRING_IN_REGEXP
      || eq.getKind() != Kind::EQUAL || input(eq[0]) != membership[0]
      || input(eq[1]) != membership[0])
  {
    return false;
  }
  // The rewriter represents R+ as R.R*.
  TNode re = membership[1];
  if (re.getKind() != Kind::REGEXP_CONCAT || re.getNumChildren() != 2
      || re[1].getKind() != Kind::REGEXP_STAR || re[1][0] != re[0]
      || re[0].getKind() != Kind::REGEXP_UNION
      || re[0].getNumChildren() > kMaxBlocks)
  {
    return false;
  }
  std::set<char32_t> alphabet;
  for (TNode r : re[0])
  {
    if (r.getKind() != Kind::STRING_TO_REGEXP || !r[0].isConst()
        || r[0].getConst<String>().size() > kMaxLength)
    {
      return false;
    }
    Word s = r[0].getConst<String>().toU32String();
    Tile pair{s, s};
    if (!mapBlock(eq[0], membership[0], pair[0])
        || !mapBlock(eq[1], membership[0], pair[1]) || pair[0] == pair[1])
    {
      return false;
    }
    for (const Word& w : pair)
    {
      alphabet.insert(w.begin(), w.end());
    }
    images.push_back(std::move(pair));
  }

  if (alphabet.empty() || alphabet.size() > 2)
  {
    return false;
  }
  pivot = Word(1, *alphabet.rbegin());
  for (auto& t : images)
  {
    for (auto& w : t)
    {
      for (auto& c : w)
      {
        c = (c == pivot[0]);
      }
    }
  }
  return true;
}

void reverseTiles(Tiles& p)
{
  for (auto& t : p)
  {
    for (auto& w : t)
    {
      std::reverse(w.begin(), w.end());
    }
  }
}

namespace {
unsigned run(const Automaton& m, const Word& w, unsigned q = 0)
{
  for (char32_t c : w)
  {
    q = m.d_edges[q][c];
  }
  return q;
}

bool covered(const Machines& m, unsigned d, const Word& u, const Word& v)
{
  size_t k = std::min(u.size(), v.size());
  if (u.compare(0, k, v, 0, k) != 0)
  {
    return true;
  }
  if (u.size() == v.size())
  {
    return false;
  }
  const Automaton& a = m[d ^ (u.size() < v.size())];
  return a.d_final[run(a, (u.size() > v.size() ? u : v).substr(k))];
}
}  // namespace

bool closed(const Tiles& p, const Machines& m, std::vector<Relation>& sims)
{
  sims.clear();
  for (const auto& a : m)
  {
    size_t n = a.d_edges.size();
    if (!n || n > kStates || a.d_final.size() != n || a.d_final[0])
    {
      return false;
    }
    for (auto& r : a.d_edges)
    {
      if (r[0] >= n || r[1] >= n)
      {
        return false;
      }
    }
  }
  for (auto& t : p)
  {
    if (!covered(m, 0, t[0], t[1]))
    {
      return false;
    }
    for (unsigned d : {0u, 1u})
    {
      auto& a = m[d];
      const Word& u = t[d];
      const Word& v = t[1 - d];
      // Short residuals must agree with a proper prefix of v.
      unsigned q = 0;
      for (size_t i = 0; i < v.size(); i++)
      {
        if (a.d_final[q] && !covered(m, d, u, v.substr(i)))
        {
          return false;
        }
        q = a.d_edges[q][v[i]];
      }
      // For every z, v.z in L implies z.u in L. Start the two
      // copies at delta(0,v) and 0 and read z in lockstep.
      Relation& rel = sims.emplace_back();
      size_t n = a.d_edges.size();
      std::vector<bool> seen(n * n, false);
      auto push = [&](unsigned i, unsigned j) {
        if (!seen[i * n + j])
        {
          seen[i * n + j] = true;
          rel.push_back({i, j});
        }
      };
      push(q, 0);
      for (size_t k = 0; k < rel.size(); k++)
      {
        auto [i, j] = rel[k];
        if (rel.size() > kPairs || (a.d_final[i] && !a.d_final[run(a, u, j)]))
        {
          return false;
        }
        for (unsigned c : {0u, 1u})
        {
          push(a.d_edges[i][c], a.d_edges[j][c]);
        }
      }
    }
  }
  return !p.empty();
}

namespace {
// State names are single letters. Reserve '@' to align relation triples.
char32_t name(unsigned i) { return kStart + i + (kStart + i >= 92); }
bool encode(NodeManager* nm,
            Tiles& p,
            const Word& pivot,
            bool back,
            const Machines& m,
            std::vector<Node>& out)
{
  if (back)
  {
    reverseTiles(p);
  }
  std::vector<Relation> rel;
  if (!closed(p, m, rel))
  {
    return false;
  }
  auto str = [&](const Word& w) { return nm->mkConst(String(w)); };
  Word keys;
  for (size_t i = 0; i < std::max(m[0].d_edges.size(), m[1].d_edges.size());
       i++)
  {
    keys += name(i);
  }
  out = {nm->mkConst(back), str(pivot), str(keys)};
  for (const auto& a : m)
  {
    Word zero, one, fin;
    for (unsigned i = 0; i < a.d_edges.size(); i++)
    {
      zero += name(a.d_edges[i][0]);
      one += name(a.d_edges[i][1]);
      if (a.d_final[i])
      {
        fin += name(i);
      }
    }
    out.insert(out.end(), {str(zero), str(one), str(fin)});
  }
  std::vector<Node> rs;
  for (auto& r : rel)
  {
    Word s;
    for (auto [i, j] : r)
    {
      s += U'@';
      s += name(i);
      s += name(j);
    }
    rs.push_back(nm->mkNode(Kind::STRING_TO_REGEXP, str(s)));
  }
  out.push_back(nm->mkNode(Kind::REGEXP_UNION, rs));
  return true;
}
}  // namespace

bool prove(TNode membership,
           TNode eq,
           std::vector<Node>& args,
           ResourceManager& rm)
{
  Tiles p;
  Word pivot;
  if (!extract(membership, eq, p, pivot))
  {
    return false;
  }
  Machines m;
  bool back = false;
  return search(p, m, back, rm)
         && encode(eq.getNodeManager(), p, pivot, back, m, args);
}

bool check(TNode membership, TNode eq, const std::vector<Node>& args)
{
  if (args.size() != 10 || args[0].getKind() != Kind::CONST_BOOLEAN)
  {
    return false;
  }
  Tiles p;
  Word pivot;
  if (!extract(membership, eq, p, pivot))
  {
    return false;
  }
  for (size_t i = 1; i < 9; i++)
  {
    if (args[i].getKind() != Kind::CONST_STRING
        || args[i].getConst<String>().size() > kStates)
    {
      return false;
    }
  }
  auto get = [&](size_t i) { return args[i].getConst<String>().toU32String(); };
  Machines m;
  for (size_t d : {0u, 1u})
  {
    Word zero = get(3 + 3 * d), one = get(4 + 3 * d), fin = get(5 + 3 * d);
    if (zero.size() != one.size())
    {
      return false;
    }
    for (size_t i = 0; i < zero.size(); i++)
    {
      auto index = [](char32_t c) -> unsigned { return c - kStart - (c > 92); };
      m[d].d_edges.push_back({index(zero[i]), index(one[i])});
      m[d].d_final.push_back(fin.find(name(i)) != Word::npos);
    }
  }
  // Recompute the least simulations. Comparing the canonical encoding
  // also rejects malformed names, extra states in the final set, etc.
  std::vector<Node> canonical;
  return encode(eq.getNodeManager(),
                p,
                pivot,
                args[0].getConst<bool>(),
                m,
                canonical)
         && args == canonical;
}
}  // namespace cvc5::internal::theory::strings::word_map
