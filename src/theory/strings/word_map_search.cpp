/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Propose regular languages of nonempty residuals. No inference
 * depends on the correctness of this search (see word_map.cpp).
 */
#include <algorithm>
#include <cadical/cadical.hpp>
#include <map>
#include <set>
#include <tuple>
#include <unordered_set>

#include "theory/strings/word_map.h"
namespace cvc5::internal::theory::strings::word_map {
namespace {
using Marks = std::array<std::vector<Word>, 2>;
bool prefix(const Word& u, const Word& v)
{
  return u.compare(0, v.size(), v) == 0;
}
template <typename F>
bool cancel(unsigned d, const Word& a, const Word& b, F add)
{
  if (prefix(a, b))
  {
    return add(d, a.substr(b.size()));
  }
  if (prefix(b, a))
  {
    return add(1 - d, b.substr(a.size()));
  }
  return true;
}

// Collect the minimal missing factors of reversed, opposite residuals.
// The high bit is a sentinel: 1 denotes epsilon, 2*s+c denotes s.c.
constexpr size_t kWidth = 19;
bool markers(Tiles p, Marks& out, ResourceManager& rm)
{
  reverseTiles(p);
  std::vector<std::pair<unsigned, Word>> todo{{0, {}}};
  std::set<std::pair<unsigned, Word>> seen;
  for (size_t i = 0; i < todo.size() && todo.size() <= 2000; i++)
  {
    auto [d, w] = todo[i];
    for (const auto& t : p)
    {
      if (!cancel(d, w + t[d], t[1 - d], [&](unsigned j, const Word& s) {
            if (s.size() <= 70 && seen.emplace(j, s).second)
            {
              todo.emplace_back(j, s);
            }
            return !s.empty();
          }))
      {
        return false;
      }
    }
  }
  for (unsigned d : {0u, 1u})
  {
    std::vector<bool> seenFactor(2u << kWidth, false);
    std::vector<unsigned> factors{1};
    seenFactor[1] = true;
    for (const auto& [side, w] : todo)
    {
      if (rm.out())
      {
        return false;
      }
      if (side == d)
      {
        continue;
      }
      for (size_t i = 0; i < w.size(); ++i)
      {
        unsigned id = 1;
        for (size_t j = i; j < w.size() && j < i + kWidth; ++j)
        {
          id = 2 * id + w[w.size() - 1 - j];
          if (!seenFactor[id])
          {
            seenFactor[id] = true;
            factors.push_back(id);
          }
        }
      }
    }
    std::sort(factors.begin(), factors.end());
    unsigned top = 1;
    for (unsigned f : factors)
    {
      if (f >= (1u << kWidth))
      {
        break;
      }
      if (f >= top * 2)
      {
        top *= 2;
      }
      for (unsigned v : {2 * f, 2 * f + 1})
      {
        // Prefix f and suffix must both occur.
        if (seenFactor[v] || !seenFactor[top | (v & (top - 1))])
        {
          continue;
        }
        Word& w = out[d].emplace_back();
        for (unsigned bit = top; bit; bit >>= 1)
        {
          w += bool(v & bit);
        }
      }
    }
  }
  return true;
}
// Words use the projected alphabet {0, 1}. In a pattern only, 2
// means Sigma*. A state is a union of patterns. We use the same
// derivatives to grow a candidate and to determinize it.
constexpr char32_t kStar = 2;
using State = std::set<Word>;
using Cover = std::array<State, 2>;

bool nullable(const State& s)
{
  return s.count(Word()) || s.count(Word(1, kStar));
}

State derivative(const State& s, char32_t c)
{
  State out;
  for (const Word& w : s)
  {
    if (w.empty())
    {
      continue;
    }
    // Sigma* can either consume c or stop immediately. Patterns
    // never have adjacent stars.
    size_t i = w.front() == kStar;
    if (i)
    {
      out.insert(w);
    }
    if (i < w.size() && w[i] == c)
    {
      out.insert(w.substr(i + 1));
    }
  }
  return out;
}

// For each pattern L and oriented block (a,b), cancel b against L.a.
// Ending early produces a concrete remainder on the other side.
// After b is consumed, the derivatives are the new same-side remainders.
bool grow(const Tiles& p,
          const Marks& marks,
          size_t k,
          Cover& cover,
          ResourceManager& rm)
{
  std::vector<std::pair<unsigned, Word>> todo{{0, {}}};
  std::array<std::vector<std::pair<Word, Word>>, 2> gaps;
  auto add = [&](unsigned d, Word w) {
    if (w.empty())
    {
      return false;
    }
    for (auto& marker : marks[d])
    {
      if (marker.size() > k)
      {
        break;
      }
      if (w.find(marker) != Word::npos)
      {
        w = kStar + marker + kStar;
        break;
      }
    }

    if (cover[d].count(w))
    {
      return true;
    }
    // Index just the one-star patterns: exact words and infixes
    // cannot subsume a longer gap of this form.
    for (const auto& [head, tail] : gaps[d])
    {
      if (w.size() >= head.size() + tail.size() && prefix(w, head)
          && w.compare(w.size() - tail.size(), tail.size(), tail) == 0)
      {
        return true;
      }
    }
    size_t i = w.find(kStar);
    if (i != Word::npos && i == w.rfind(kStar))
    {
      gaps[d].emplace_back(w.substr(0, i), w.substr(i + 1));
    }
    cover[d].insert(w);
    todo.emplace_back(d, std::move(w));
    return true;
  };
  for (size_t i = 0; i < todo.size(); ++i)
  {
    auto [d, w] = todo[i];
    if (todo.size() > 501 || w.size() > 122 || rm.out())
    {
      return false;
    }
    bool literal = w.find(kStar) == Word::npos;
    for (auto& t : p)
    {
      if (literal)
      {
        if (!cancel(d, w + t[d], t[1 - d], add))
        {
          return false;
        }
        continue;
      }
      State s{w + t[d]};
      auto& b = t[1 - d];
      for (size_t j = 0; j < b.size() && !s.empty(); ++j)
      {
        if (nullable(s))
        {
          add(1 - d, b.substr(j));
        }
        s = derivative(s, b[j]);
      }
      if (nullable(s))
      {
        return false;
      }
      for (auto& next : s)
      {
        add(d, next);
      }
    }
  }
  return true;
}

bool build(const State& start, Automaton& a, ResourceManager& rm)
{
  std::map<State, unsigned> ids;
  std::vector<const State*> todo;
  auto intern = [&](State s) {
    if (s.count(Word(1, kStar)))
    {
      s = {Word(1, kStar)};
    }
    auto [it, added] = ids.emplace(std::move(s), ids.size());
    if (added)
    {
      todo.push_back(&it->first);
    }
    return it->second;
  };
  intern(start);
  for (size_t i = 0; i < todo.size(); ++i)
  {
    if (todo.size() > 3000 || rm.out())
    {
      return false;
    }
    auto& s = *todo[i];
    a.d_final.push_back(nullable(s));
    a.d_edges.push_back({intern(derivative(s, 0)), intern(derivative(s, 1))});
  }
  return true;
}
void compact(Automaton& a)
{
  std::vector<unsigned> part(a.d_final.begin(), a.d_final.end());
  for (;;)
  {
    std::map<std::array<unsigned, 3>, unsigned> ids;
    std::vector<unsigned> next;
    for (size_t i = 0; i < part.size(); i++)
    {
      auto [l, r] = a.d_edges[i];
      std::array<unsigned, 3> key{part[i], part[l], part[r]};
      next.push_back(ids.emplace(key, ids.size()).first->second);
    }
    if (part == next)
    {
      Automaton b;
      b.d_edges.resize(ids.size());
      b.d_final.resize(ids.size());
      for (size_t i = 0; i < part.size(); i++)
      {
        auto [l, r] = a.d_edges[i];
        b.d_edges[part[i]] = {part[l], part[r]};
        b.d_final[part[i]] = a.d_final[i];
      }
      a = std::move(b);
      return;
    }
    part.swap(next);
  }
}

// Inverse image of deleting the non-y character after y. State 2*i+b
// remembers state i and whether the previous letter was y. Disallow
// pending y at the end of an accepted remainder. This is a proposal:
// only the closure check on the uncompressed images can justify it.
void lift(Automaton& a, unsigned y)
{
  Automaton b;
  for (unsigned i = 0; i < a.d_edges.size(); ++i)
  {
    Row row{2 * a.d_edges[i][0], 2 * a.d_edges[i][1]};
    ++row[y];
    b.d_edges.push_back(row);
    row[1 - y] = 2 * i;
    b.d_edges.push_back(row);
    b.d_final.insert(b.d_final.end(), {a.d_final[i], false});
  }
  a = std::move(b);
}

// Try covers obtained by admitting longer missing factors, using
// both sides together. Avoid repeating a search if neither side changed.
bool gaps(const Tiles& p,
          const Tiles& test,
          unsigned y,
          Machines& out,
          ResourceManager& rm)
{
  Marks words;
  if (!markers(test, words, rm))
  {
    return false;
  }
  std::set<size_t> widths;
  for (auto& list : words)
  {
    for (auto& w : list)
    {
      widths.insert(std::max<size_t>(3, w.size()));
    }
  }
  for (auto k : widths)
  {
    if (rm.out())
    {
      return false;
    }
    rm.spendResource(Resource::TheoryCheckStep);
    Cover cover;
    Machines m;
    if (!grow(test, words, k, cover, rm) || !build(cover[0], m[0], rm)
        || !build(cover[1], m[1], rm))
    {
      continue;
    }
    for (auto& a : m)
    {
      if (y < 2)
      {
        lift(a, y);
      }
      compact(a);
    }
    std::vector<Relation> sims;
    if (closed(p, m, sims))
    {
      out = std::move(m);
      return true;
    }
  }
  return false;
}
// Synthesize a small pair of DFAs with one-hot transition rows.
// Simulation variables overapproximate synchronized reachability. SAT
// models are merely proposals; UNSAT and budget exhaustion mean no result.
class Encoder : public CaDiCaL::Terminator
{
  using Vec = std::vector<int>;
  using Matrix = std::vector<Vec>;

 public:
  Encoder(unsigned n, ResourceManager& rm) : d_n(n), d_rm(rm)
  {
    d_solver.set("quiet", 1);
    clause({1});
    for (unsigned d : {0u, 1u})
    {
      Vec seen(n, -1);
      seen[0] = 1;
      for (unsigned i = 0; i < n; i++)
      {
        d_fin[d].push_back(fresh());
        for (unsigned c : {0u, 1u})
        {
          Vec row = oneHot();
          // Symmetry breaking: number states in order of discovery.
          for (unsigned j = n - 1; j > 0; --j)
          {
            clause({-row[j], seen[j - 1]});
            int z = fresh();
            clause({-z, seen[j], row[j]});
            clause({z, -seen[j]});
            clause({z, -row[j]});
            seen[j] = z;
          }
          d_edge[d][c].push_back(row);
        }
      }
      clause({-d_fin[d][0]});
    }
  }
  bool terminate() override { return d_rm.out(); }
  bool solve(const Tiles& p, Machines& m)
  {
    for (auto& t : p)
    {
      cancel(0, t[0], t[1], [&](unsigned d, const Word& s) {
        clause({accept(d, s)});
        return true;
      });
      for (unsigned d : {0u, 1u})
      {
        if (d_rm.out())
        {
          return false;
        }
        auto& a = t[d];
        auto& b = t[1 - d];
        for (size_t k = 1; k < b.size(); k++)
        {
          cancel(d, a, b.substr(k), [&](unsigned j, const Word& w) {
            clause({-accept(d, b.substr(0, k)), accept(j, w)});
            return true;
          });
        }
        simulate(d, a, b);
      }
    }
    d_solver.limit("conflicts", d_n < 6 ? 3500 : 9000);
    d_solver.connect_terminator(this);
    int result = d_solver.solve();
    d_solver.disconnect_terminator();
    if (result != 10)
    {
      return false;
    }
    for (unsigned d : {0u, 1u})
    {
      for (unsigned i = 0; i < d_n; i++)
      {
        m[d].d_final.push_back(d_solver.val(d_fin[d][i]) > 0);
        Row& row = m[d].d_edges.emplace_back();
        for (unsigned c : {0u, 1u})
        {
          const Vec& r = d_edge[d][c][i];
          row[c] = std::find_if(r.begin(),
                                r.end(),
                                [&](int v) { return d_solver.val(v) > 0; })
                   - r.begin();
        }
      }
    }
    return true;
  }

 private:
  int fresh() { return ++d_last; }
  void clause(const Vec& v)
  {
    for (int i : v)
    {
      d_solver.add(i);
    }
    d_solver.add(0);
  }
  Vec oneHot()
  {
    Vec r;
    for (unsigned i = 0; i < d_n; i++)
    {
      int z = fresh();
      for (int j : r)
      {
        clause({-z, -j});
      }
      r.push_back(z);
    }
    clause(r);
    return r;
  }

  Vec read(unsigned d, unsigned i, const Word& s)
  {
    if (s.empty())
    {
      Vec r(d_n, -1);
      r[i] = 1;
      return r;
    }
    if (s.size() == 1)
    {
      return d_edge[d][s[0]][i];
    }
    auto key = std::make_tuple(d, i, s);
    auto it = d_reads.find(key);
    if (it != d_reads.end())
    {
      return it->second;
    }
    Vec prev = read(d, i, s.substr(0, s.size() - 1)), out = oneHot();
    for (unsigned j = 0; j < d_n; j++)
    {
      for (unsigned k = 0; k < d_n; k++)
      {
        clause({-prev[j], -d_edge[d][s.back()][j][k], out[k]});
      }
    }
    d_reads.emplace(key, out);
    return out;
  }
  int accept(unsigned d, const Word& s, unsigned start = 0)
  {
    auto [it, freshKey] = d_accept.emplace(std::make_tuple(d, start, s), 0);
    if (!freshKey)
    {
      return it->second;
    }
    Vec last = read(d, start, s);
    int z = it->second = fresh();
    for (unsigned i = 0; i < d_n; i++)
    {
      clause({-last[i], -d_fin[d][i], z});
      clause({-last[i], d_fin[d][i], -z});
    }
    return z;
  }
  Matrix matrix()
  {
    Matrix a(d_n, Vec(d_n));
    for (auto& r : a)
    {
      for (auto& c : r)
      {
        c = fresh();
      }
    }
    return a;
  }
  void simulate(unsigned d, const Word& a, const Word& b)
  {
    Matrix rel = matrix();
    Vec start = read(d, 0, b);
    for (unsigned i = 0; i < d_n; i++)
    {
      clause({-start[i], rel[i][0]});
      for (unsigned j = 0; j < d_n; j++)
      {
        clause({-rel[i][j], -d_fin[d][i], accept(d, a, j)});
      }
    }
    for (auto& edge : d_edge[d])
    {
      Matrix mid = matrix();
      for (unsigned i = 0; i < d_n; i++)
      {
        for (unsigned j = 0; j < d_n; j++)
        {
          for (unsigned k = 0; k < d_n; k++)
          {
            clause({-rel[i][j], -edge[i][k], mid[k][j]});
            clause({-mid[i][j], -edge[j][k], rel[i][k]});
          }
        }
      }
    }
  }
  unsigned d_n;
  ResourceManager& d_rm;
  CaDiCaL::Solver d_solver;
  int d_last = 1;
  std::array<Vec, 2> d_fin;
  std::array<std::array<Matrix, 2>, 2> d_edge;
  std::map<std::tuple<unsigned, unsigned, Word>, Vec> d_reads;
  std::map<std::tuple<unsigned, unsigned, Word>, int> d_accept;
};

// Try the original alphabet, then fold yx to y in the absence of
// block-final y. In that case no fold can cross a block boundary.
bool patterns(const Tiles& p, Machines& m, ResourceManager& rm)
{
  if (gaps(p, p, 2, m, rm))
  {
    return true;
  }
  Tiles test = p;
  unsigned y = 2;
  for (auto& pair : test)
  {
    for (Word& w : pair)
    {
      if (w.empty())
      {
        continue;
      }
      if (w.back() == y)
      {
        return false;
      }
      y = 1 - w.back();
      Word yx{char32_t(y), char32_t(1 - y)};
      for (auto j = w.find(yx); j != Word::npos; j = w.find(yx, j + 1))
      {
        w.erase(j + 1, 1);
      }
    }
  }
  return test != p && gaps(p, test, y, m, rm);
}

}  // namespace

bool search(const Tiles& p,
            Machines& machines,
            bool& reverse,
            ResourceManager& rm)
{
  size_t volume = 0;
  for (const auto& t : p)
  {
    volume += t[0].size() + t[1].size();
  }
  Tiles opposite = p;
  reverseTiles(opposite);
  // Try both orientations before increasing the state budget.
  // A one-state automaton rejects every word (immediate mismatch).
  for (unsigned n : {1u, 2u, 3u, 4u, 5u, 6u, 8u})
  {
    if (n == 2)
    {
      if (volume > 128)
      {
        return false;
      }
      // A two-block solution rules out a certificate immediately.
      for (const auto& a : p)
      {
        for (const auto& b : p)
        {
          if (a[0] + b[0] == a[1] + b[1])
          {
            return false;
          }
        }
      }
    }
    for (bool back : {false, true})
    {
      const Tiles& r = back ? opposite : p;
      if (rm.out())
      {
        return false;
      }
      reverse = back;
      if (n == 5 && patterns(r, machines, rm))
      {
        return true;
      }
      rm.spendResource(Resource::TheoryCheckStep);
      Machines m;
      if (n == 1)
      {
        m.fill(Automaton{{{0, 0}}, {false}});
      }
      else if (!Encoder(n, rm).solve(r, m))
      {
        continue;
      }
      std::vector<Relation> sims;
      if (closed(r, m, sims))
      {
        machines = std::move(m);
        return true;
      }
    }
  }
  return false;
}
}  // namespace cvc5::internal::theory::strings::word_map
