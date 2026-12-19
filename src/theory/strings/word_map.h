/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Certificates for conflicts between two homomorphic images of R+.
 */
#include "cvc5_private.h"

#ifndef CVC5__THEORY__STRINGS__WORD_MAP_H
#define CVC5__THEORY__STRINGS__WORD_MAP_H

#include <array>
#include <string>
#include <vector>

#include "expr/node.h"
#include "util/resource_manager.h"

namespace cvc5::internal::theory::strings::word_map {
using Word = std::u32string;
using Tile = std::array<Word, 2>;
using Tiles = std::vector<Tile>;
using Row = std::array<unsigned, 2>;
struct Automaton
{
  std::vector<Row> d_edges;
  std::vector<bool> d_final;
};
using Machines = std::array<Automaton, 2>;
using Relation = std::vector<Row>;
/** Return the common input of a chain of literal letter replacements. */
TNode input(TNode t);
/** Search for a certificate. No result means no inference. */
bool prove(TNode membership,
           TNode eq,
           std::vector<Node>& args,
           ResourceManager& rm);
/** Replay a supplied certificate. Never calls the search routine. */
bool check(TNode membership, TNode eq, const std::vector<Node>& args);
/** Check the closure invariant of a pair of automata in the specified
 * direction. */
bool closed(const Tiles& p, const Machines& m, std::vector<Relation>& sims);
/** Bounded, incomplete search on a binary projection. */
bool search(const Tiles& p,
            Machines& machines,
            bool& reverse,
            ResourceManager& rm);
/** Reverse each image in place. */
void reverseTiles(Tiles& p);
}  // namespace cvc5::internal::theory::strings::word_map
#endif
