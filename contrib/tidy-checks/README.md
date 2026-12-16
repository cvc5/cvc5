# cvc5 clang-tidy checks

This directory builds `Cvc5TidyChecks.so`, a clang-tidy plugin module
(`cvc5-module`) that registers cvc5-specific checks. The checks are enabled by
the `cvc5-*` entry in the top-level [`.clang-tidy`](../../.clang-tidy).
The "Check node id determinism" job of the
[CI workflow](../../.github/workflows/ci.yml) runs `cvc5-node-id-determinism`
on every push and pull request. (The nightly `static-analysis` build of the
cvc5 buildbot runs clang-tidy without the plugin, with the `cvc5-*` checks
disabled.)

Currently one check is provided: `cvc5-node-id-determinism`.

## `cvc5-node-id-determinism`

### Why it exists

cvc5 assigns every `Node` a unique id drawn from a global counter,
`NodeManager::d_nextId`. Only two functions create a new id from it:
`NodeManager::mkConstInternal` and `NodeBuilder::constructNV`. Both look the
node up in the node manager's pool first and return the existing node when they
find one, so a call creates a new id only when the node is genuinely new.

C++ leaves the evaluation order of function arguments and of most binary
operands *unspecified*. So in

```cpp
Node n = nm->mkNode(Kind::AND, f(), g());
```

a compiler may call `f()` before `g()` or the other way around. If both
transitively create node ids, the two nodes end up with ids swapped depending
on the compiler, its version, or the optimization level. Node ids feed into
term ordering and hashing, so this leaks out as different solver behaviour —
different answers on `sat`/`unsat` traces, different models, unreproducible
runs — from source that looks deterministic.

The check finds these expressions and, where it can, rewrites them.

### What it flags

An expression is reported when **two or more** calls that create node ids
appear in a context the compiler is free to reorder. A single such call cannot
race with itself, so it is never reported.

Following the C++17 sequencing rules (P0145R3):

| Context | Treated as | Behaviour |
| --- | --- | --- |
| Function/method arguments `f(a, b)` | unsequenced | flagged |
| Constructor arguments `T(a, b)` | unsequenced | flagged |
| Most binary operators `a + b`, `a * b`, `a == b` | unsequenced | flagged |
| Assignment `a = b`, compound assignment `a += b` | sequenced (RHS before LHS) | each side checked independently |
| `a << b`, `a >> b` (built-in and overloaded) | sequenced left-to-right | not flagged |
| `a && b`, `a \|\| b`, `a , b` | sequenced | not flagged |
| Braced init `T{a, b}`, `f({a, b})` | sequenced left-to-right | not flagged |

### How to fix a warning

**For `mkNode` with more than one child argument**, the check emits a fix-it:
wrap the children in braces. A braced-init-list is sequenced left-to-right, so
the ids are created in source order.

```cpp
// flagged
Node n = nm->mkNode(Kind::AND, f(), g());
// fixed (this is what the fix-it produces)
Node n = nm->mkNode(Kind::AND, {f(), g()});
```

Apply it with `run-clang-tidy -fix ...`, or by hand.

**Everywhere else**, hoist the calls into named locals so that the order is
written down explicitly:

```cpp
// flagged: both getSort() calls can create ids, in unspecified order
assert(t.getSort() == tt.getSort());
// fixed
Sort t_sort = t.getSort();
Sort tt_sort = tt.getSort();
assert(t_sort == tt_sort);
```

(That example is from
[`test/api/cpp/issues/proj-issue337.cpp`](../../test/api/cpp/issues/proj-issue337.cpp).)

Note that declarations are separate full-expressions, so splitting into two
statements is always sufficient. Do **not** silence a report by reordering the
arguments — that changes which id is assigned first without making the order
defined.

### How it works

The check does not know by itself which functions create node ids: that
depends on call chains across the whole program, while clang-tidy analyzes one
translation unit at a time. It therefore runs in three passes, so that only one
global step is needed and it is cheap:

1. **Dump.** With the `DumpDir` option, the check reports nothing. For each
   translation unit it writes a file into `DumpDir` with the call graph of the
   functions defined in the project, and with every unsequenced site in which
   at least two operands call project functions. The `SourceRoot` option
   defines the project as the files below that directory. It should include the
   build directory, so that header-only dependencies instantiated with cvc5
   types (symfpu) are covered. By default, every non-system header is part of
   the project.
2. **Compute.** [`node_id_determinism_report.py`](node_id_determinism_report.py)
   reads all dumps, computes the NodeId-dependent functions as the transitive
   closure of the callers of `mkConstInternal` and `constructNV`, and flags
   the sites where at least two operands call such functions. It prints them,
   writes the ids of the dependent functions (`--write-dependency-ids`), and
   writes a set of translation units containing all flagged sites
   (`--write-flagged-files`).
3. **Report.** With the `NodeIdDependencyIdListPath` option, the check matches
   functions by the ids written in step 2. clang-tidy re-checks only the
   selected translation units and reports the sites as usual diagnostics, with
   fix-its, and honoring `NOLINT` comments. When nothing is flagged, nothing is
   re-checked.

Without either `DumpDir` or `NodeIdDependencyIdListPath`, the check reports
nothing (it prints a warning to stderr).

Functions are identified by their mangled names, so overloads and template
instantiations are kept apart, and names are never compared as strings. The
script runs in under a second; step 3 takes a few seconds when there are
findings.

## Running the checks locally

The plugin must be built against the **same LLVM/Clang version** as the
`clang-tidy` binary that loads it. The CI job uses 22: it runs on a pinned
Ubuntu 26.04 image, which comes with it. Adjust `LLVM_VERSION` below if your
toolchain differs.

cvc5 does not have to be compiled: the `cvc5-prerequisites` target only builds
the generated sources and the dependencies that clang-tidy needs to parse cvc5.

```bash
export LLVM_VERSION=22

# Build the plugin
mkdir -p deps/cvc5-tidy-checks && cd deps/cvc5-tidy-checks
cmake ../../contrib/tidy-checks/ \
      -DLLVM_DIR=/usr/lib/llvm-$LLVM_VERSION/lib/cmake/llvm \
      -DClang_DIR=/usr/lib/llvm-$LLVM_VERSION/lib/cmake/clang
make -j$(nproc)
cd ../..

# Configure cvc5 and generate its sources
export CC=clang-$LLVM_VERSION CXX=clang++-$LLVM_VERSION
TIDY="run-clang-tidy-$LLVM_VERSION -clang-tidy-binary clang-tidy-$LLVM_VERSION \
      -quiet -load deps/cvc5-tidy-checks/Cvc5TidyChecks.so -p build"
./configure.sh --auto-download unrestricted --assertions
make -C build -j$(nproc) cvc5-prerequisites
mkdir -p build/node-id/dump

# 1. Dump the call graph and the candidate sites
$TIDY -config="{Checks: '-*,cvc5-node-id-determinism', CheckOptions: [
  {key: cvc5-node-id-determinism.DumpDir, value: '$(pwd)/build/node-id/dump'},
  {key: cvc5-node-id-determinism.SourceRoot, value: '$(pwd)'}]}"

# 2. Compute the NodeId-dependent functions and select the files to report.
#    Sites in third-party headers below deps/ are ignored, as clang-tidy does
#    not report diagnostics in system headers.
python3 contrib/tidy-checks/node_id_determinism_report.py \
        --ignore-path-regex /deps/ \
        --write-dependency-ids build/node-id/ids.txt \
        --write-flagged-files build/node-id/flagged.txt \
        build/node-id/dump

# 3. Report the flagged sites with clang-tidy (run-clang-tidy selects files
#    by regular expression)
[ -s build/node-id/flagged.txt ] && $TIDY -config="{Checks: '-*,cvc5-node-id-determinism',
  HeaderFilterRegex: '.*', CheckOptions: [
  {key: cvc5-node-id-determinism.NodeIdDependencyIdListPath,
   value: '$(pwd)/build/node-id/ids.txt'}]}" \
  $(sed 's/[.+]/\\&/g; s/^/^/; s/$/$/' build/node-id/flagged.txt)
```

`-clang-tidy-binary` is only needed where the unversioned `clang-tidy` on
`PATH` is missing or of a different version, as in the CI image, whose
default LLVM is 21.

Add `-fix` to step 3 to apply the `mkNode` fix-its. Add `-warnings-as-errors
"*"` to make any report fail, as the CI job does.

## Adding a new check

1. Add `MyCheck.{h,cpp}` deriving from `ClangTidyCheck`.
2. Add the `.cpp` to the `add_library` call in
   [`CMakeLists.txt`](CMakeLists.txt).
3. Register it in
   [`Cvc5TidyModule.cpp`](Cvc5TidyModule.cpp) with a `cvc5-`-prefixed name; the
   `cvc5-*` glob in the top-level `.clang-tidy` then picks it up automatically.

Note that `Cvc5TidyModule.cpp` includes `clang-tidy/ClangTidyModuleRegistry.h`,
which is deprecated: it is removed in LLVM 24, and its symbols move to
`ClangTidyModule.h`. The include has to be updated before the checks can be
built against LLVM 24 or newer.
