This file contains a summary of important user-visible changes.

cvc5 1.5.1 prerelease
=====================

- **Platforms**: Dropped official support for macOS on Intel (x86_64).
  Binaries, Python wheels and Java JARs are no longer built for this
  platform, and it is no longer tested in CI. Only macOS on Apple silicon
  (arm64) is officially supported. Support for cross-compiling an ARM64
  binary on x86_64 macOS (`./configure.sh --arm64`) has been removed;
  `--arm64` now only supports Linux hosts.

- If an error occurs while assertions are processed or solved, e.g., a logic
  exception for a non-linear term in a linear logic, the solver can no longer
  be used. Later calls that process assertions or solve, including `push`,
  `check-sat`, `check-sat-assuming` and `reset-assertions`, raise an error, and
  a new solver must be created. Previously, the solver continued after such
  errors, and later results could be wrong. Terms that are not supported by
  the logic, e.g., function terms in a logic that is not higher-order, are
  still rejected before anything is processed. The solver remains usable
  after such an error, and queries report it until the assertion is popped.
  Global definitions cannot be popped and are kept by `reset-assertions`, so
  queries keep reporting an error in a global definition.

- **API**: Added `Datatype::hasNestedRecursion()`
  (`cvc5_dt_has_nested_recursion()` in C) to the C++, C, Python and Java APIs,
  which determines if a datatype has nested recursion, e.g., a datatype `D`
  with a selector of sort `(Array Int D)`.

- **Parser**: With `--strict-parsing`, datatype definitions with nested
  recursion are now rejected at parsing time. Previously, they were only
  rejected once a constraint involving them was solved. (#11997)

- `--proof-granularity` is now an expert option available only in
  unrestricted mode. Some settings can leave trusted steps in proofs.
  In safe mode, omit this option even when requesting the default CPC
  granularity, `dsl-rewrite`.

- **Proofs**: Added support for checking CPC proofs with **Kairos**, a fast
  proof checker written in Lean that is proven to accept only the proofs
  that Logos accepts. Kairos can be installed with
  `./contrib/get-kairos-checker`. The regression tester `cpc-logos` is
  replaced by `cpc-kairos`.

- `get-qe` and `get-qe-disjunct` (`Solver::getQuantifierElimination()` and
  `Solver::getQuantifierEliminationDisjunct()`) now count as queries. Without
  incremental solving, they raise an error if another query (e.g.,
  `check-sat`, `check-sat-assuming` or `get-qe`) was made since the last
  `reset-assertions`, and a later query without a reset raises an error.
  Previously, the query of `get-qe` remained asserted when not solving
  incrementally, so later answers could be wrong.

- `reset-assertions` now permits another query without incremental solving
  and invalidates the result of the previous query.

- The minimum value of `--strings-alpha-card` is now 128 so the string
  alphabet includes all ASCII characters required by Ethos.

- `block-model` and `block-model-values` (`Solver::blockModel()` and
  `Solver::blockModelValues()`) are no longer supported in safe mode.

cvc5 1.5.0
==========

- Added a **terminator** to the C++, C, Python and Java APIs (class
  `Terminator` and `Solver::setTerminator()`, `cvc5_set_terminator()` in C,
  interface `ITerminator` in Java), which allows to terminate running queries,
  e.g., from another thread. Terminated queries return `unknown` with
  explanation `UnknownExplanation::INTERRUPTED`. In Python, this also allows to
  interrupt queries via `Ctrl-C` while a terminator is connected.
    
- Fixes a bug where function definitions did not invalidate previous
  satisfiability query results, allowing access to stale models and other
  query-dependent information. (#13077)

- **Arithmetic**: Added a new extension of the arithmetic solver for solving
  liastar (LIA*) constraints. The new predicate `int.star-contains` denotes
  membership in a star set. The extension depends on Normaliz, which is
  available in builds configured with `--normaliz` (requires `--gpl`); other
  builds raise a logic exception.

- **API**
  * Removed all previously deprecated API functions.
    **Note**: this is a breaking change.
    - **C++**: the `Solver` functions for creating sorts, terms, operators,
      datatype declarations and grammars (`Solver::getBooleanSort()`,
      `Solver::mkTerm()`, `Solver::mkConst()`, `Solver::mkGrammar()`, ...),
      use the corresponding `TermManager` functions instead; constructor
      `Solver::Solver()`, use `Solver::Solver(TermManager&)`; constructor
      `parser::SymbolManager(Solver*)`, use
      `parser::SymbolManager(TermManager&)`; `std::wstring
      Term::getStringValue()` and `TermManager::mkString(const std::wstring&)`,
      use `Term::getU32StringValue()` and
      `TermManager::mkString(const std::u32string&)`; `kindToString()` and
      `sortKindToString()`, use `std::to_string()`; fields
      `OptionInfo::isExpert` and `OptionInfo::isRegular`, use
      `OptionInfo::category`.
    - **C**: `cvc5_term_get_string_value()`, use
      `cvc5_term_get_u32string_value()`; `cvc5_mk_string_from_wchar()`, use
      `cvc5_mk_string_from_char32()`; fields `Cvc5OptionInfo::is_expert` and
      `Cvc5OptionInfo::is_regular`, use `Cvc5OptionInfo::category`.
    - **Java**: the `Solver` functions for creating sorts, terms, operators,
      datatype declarations and grammars, use the corresponding `TermManager`
      functions instead; constructor `Solver()`, use `Solver(TermManager)`;
      constructor `SymbolManager(Solver)`, use `SymbolManager(TermManager)`;
      class `Context` (`Context.deletePointers()`), native memory is now
      released automatically (see below) and can be released
      deterministically via `deletePointer()` or `TermManager.close()`.
    - **Python**: the `Solver` functions for creating sorts, terms, operators,
      datatype declarations and grammars, use the corresponding `TermManager`
      functions instead, including `Solver.mkSkolem()` and
      `Solver.getNumIndicesForSkolemId()`; constructing a `SymbolManager` from
      a `Solver`, use `SymbolManager(TermManager)`. A `Solver` must now be
      constructed from a `TermManager` (`Solver(tm)`); `Solver()` no longer
      implicitly creates a new term manager.
  * Removed the experimental kind `Kind::EQ_RANGE` (SMT-LIB: `eqrange`) for
    equality of two arrays over an index range, and the corresponding proof
    rewrite rule `ProofRewriteRule::ARRAYS_EQ_RANGE_EXPAND`.
    **Note**: this is a breaking change.
  * New function `TermManager::mkGrammar()` (C++), `TermManager.mkGrammar()`
    (Java, Python) for creating SyGuS grammars. A grammar is associated with
    a term manager, not with a solver, and can be used with any solver
    instance that uses this term manager.
  * **C API**: `cvc5_mk_grammar()` now takes a term manager
    (`Cvc5TermManager*`) instead of a solver instance (`Cvc5*`). Grammars are
    now managed by the term manager, like sorts and terms: they are no longer
    released when the solver is deleted, but via `cvc5_grammar_release()` or
    `cvc5_term_manager_release()`.
    **Note**: this is a breaking change.
  * `Solver::getQuantifierElimination()`,
    `Solver::getQuantifierEliminationDisjunct()`, `Solver::getAbduct()` and
    `Solver::getInterpolant()` now raise an exception if the given formula
    contains free variables. (#13066)
  
- **C++ API**
  * `Statistics::begin()` now skips internal and defaulted statistics by
    default, as documented. This also affects iterating over `Statistics` in
    the Java API (`Statistics.iterator()`). Pass `true` for both arguments to
    visit all statistics.
    
- **Java API**
  * Native memory is now released automatically: the native object behind a
    Java object (term manager, solver, term, sort, ...) is freed once the Java
    object is no longer reachable. Native objects are no longer kept alive by a
    global registry, and creating them no longer takes a global lock, so
    applications that use separate term managers in separate threads scale
    without contention or unbounded memory growth. Memory can still be
    released deterministically via `deletePointer()`; `TermManager`, `Solver`,
    `SymbolManager` and `InputParser` additionally implement `AutoCloseable`.
    `TermManager.close()` frees the native objects of a term manager and of
    all objects derived from it at once, without waiting for the garbage
    collector, while `TermManager.deletePointer()` frees only the term
    manager itself and keeps the objects derived from it usable.
  * Using an object after its native memory has been released, via
    `deletePointer()` or `close()`, now raises an `IllegalStateException`
    instead of crashing the JVM.
  * `Solver.getTermManager()` now returns the same `TermManager` object on
    every call, which is equal to the term manager the solver was created
    with, and `InputParser.getSolver()` and `InputParser.getSymbolManager()`
    return the objects the parser was created with. Previously, they returned
    new wrappers around the same native objects, and releasing such a wrapper
    as well as the original freed the native object twice.
  * Plugin and oracle callbacks may now be invoked from a thread other than
    the one that registered them, and an exception thrown by a callback is
    now reported as a `CVC5ApiException` instead of crashing the JVM.
  * The helper functions `Utils.getSorts()`, `Utils.getTerms()` and
    `Utils.getProofs()`, which wrap raw native pointers, are no longer public.
  * The minimum required Java version is now 11 (previously 8).

- Fixed a race in builds with CoCoA support when solvers are created
  concurrently in different threads: the initialization of the CoCoA global
  manager is now thread-safe. Previously, the losing thread crashed the
  process with an uncaught `CoCoA::ErrorInfo` exception.

- Fixed incorrect encodings in SymFPU for some **experimental floating-point
  formats** (`--fp-exp`), which could cause wrong answers, invalid models,
  errors ("resulting bit-vector size is too large") or assertion failures.
  If cvc5 is configured without MPFR,
  this also affected constant folding. Formats Float16, Float32, Float64 and
  Float128 are not affected. Affected were:
  * `fp.roundToIntegral` and `to_fp` conversions from floating-point and
    signed/unsigned bit-vector terms, e.g., in `(_ FloatingPoint 3 4)` and
    `(_ FloatingPoint 3 5)`.
  * Formats with significand size <= 3, e.g., `(_ FloatingPoint 2 3)`
    (#13072), and formats with exponent size 2 and a significand size that is
    a power of two, e.g., `(_ FloatingPoint 2 4)`.

  The SymFPU version built by cvc5 is now patched to fix these issues
  (`cmake/deps-utils/symfpu-0001-*.patch` and `symfpu-0002-*.patch`).
  Note that a patched version of SymFPU is now required. In practice, since
  upstream SymFPU does not include these patches, cvc5 now always builds its
  own patched version instead of using a system-wide SymFPU.

- Fixed an assertion failure in SymFPU when constant folding `fp.to_sbv` if the
  result is the minimum signed value of the target bit-width, e.g., for `-8.0`
  to a signed 4-bit bit-vector, or undefined, e.g., for `-2^n` to a signed
  `n`-bit bit-vector. This only affected builds with assertions enabled that
  are configured without MPFR (`--no-mpfr`), including when evaluating terms in
  a model (e.g., with `--check-models`). Results and the bit-blasted encoding
  are unchanged. The SymFPU version built by cvc5 is now patched to fix this
  (`cmake/deps-utils/symfpu-0004-*.patch`). (#12734)

- **Coverings**: fix a bug on `makeFinestSquareFreeBasis`. In certain cases
  this function was returning a set of polynomials that are not pairwise
  coprime, which led to wrong answers by the coverings solver. We fix this
  on PR #13184.

- Fixes **model soundness** issues in:
  * the theory of arrays, where reads over writes were simplified in lemmas
    based on disequalities between indices (#13215);
  * the CaDiCaL propagator, where theory decision requests were not
    prioritized, e.g., for regular expression memberships (a regression in
    cvc5 1.4.0, #13216);
  * `--finite-model-find` together with `--sort-inference`;
  * `table.join` and `rel.table_join` with more than one pair of columns;
  * finite datatypes built from instantiated parametric datatypes, which were
    considered infinite (#13118);
  * `--strings-alpha-card=1`.

- Fixes **refutation soundness** issues in:
  * the symmetry breaker for uninterpreted functions (enabled by default);
  * the reductions of inverse trigonometric functions (#13174);
  * the finite field solver with `--ff-solver=split` (#13108).

- **Arithmetic**: Updated defaults for quantifier-free non-linear arithmetic.
  The linear Diophantine equation solver (`--dio-solver`), whose performance
  was significantly improved, is no longer disabled in quantifier-free
  non-linear logics. Zero-sign lemmas for monomials are now sent eagerly
  (`--nl-ext-initial-sign-lemmas`) by default, apart from in logics with
  quantifiers.

- **Datatypes**: Parametric datatypes that are not regular, i.e., whose
  recursive occurrences are applied to type arguments other than their
  parameters or ground types, e.g., a datatype `D` with parameter `X` and a
  constructor taking an argument of sort `(D (Array X X))`, are now rejected
  when they are declared. Previously, cvc5 could fail to terminate on inputs
  with such datatypes.

- **Strings**: The option `--strings-alpha-card=N`, which sets the cardinality
  of the alphabet of characters for strings, is now a common option and can
  be set up to 1114112, i.e., the full Unicode range. If `N` is larger than
  the default (196608, as in SMT-LIB), escape sequences in string literals may
  denote code points up to `N-1`. CPC proofs generated with this option, for
  `N` at least 128, can be checked by Ethos with `--max-code-point=N-1`.

- Option `produce-unsat-assumptions` no longer enables unsat cores: only the
  assumptions of `check-sat-assuming` are now passed to the SAT solver as
  assumptions, which improves performance on incremental problems with many
  assertions and calls to `check-sat-assuming`. Note that `get-unsat-core` now
  requires `produce-unsat-cores` to be enabled, as required by SMT-LIB.

- Options `--bv-to-bool`, `--bool-to-bv` and `--pre-skolem-quant` are now
  marked as not supporting proofs, and can thus no longer be set in safe mode.

- **Parser**: Ambiguous occurrences of overloaded symbols, e.g., of a
  user-declared constant `true` of sort `Int`, now raise an error and require a
  type cast via `as`. (#13073) Testers of tuples, e.g., `((_ is tuple) x)`, are
  no longer supported. Further fixes include corner cases in the lexer (e.g.,
  `(_ bv-1 4)` is no longer accepted as a bit-vector constant), `set-info` with
  attributes without a value, `get-assignment` (#13120), and `reset` and
  `reset-assertions` (#13119, #13121).

- **Build**
  * Added the configure option `--mimalloc`, which downloads and links the
    [mimalloc](https://github.com/microsoft/mimalloc) memory allocator into
    the `cvc5` binary (requires `--auto-download`). This significantly
    improves performance on Linux and macOS. The cvc5 library is not affected.
    The Linux and macOS release binaries are now built with this option.
  * The Linux and macOS release binaries are now built with interprocedural
    optimization (`--ipo`). Further, GMP, MPFR and GLPK are now compiled with
    optimization when built by cvc5. Previously, they were compiled without
    optimization, which affected the release binaries and the Python wheels.
  * Added CMake build types `Unrestricted`, `Stable` and `Safe`, which match
    the build types of `configure.sh`. CMake build type `Production` is
    deprecated and now an alias for `Unrestricted`.
  * PyPy wheels are no longer built.
  * Linux Python wheels no longer report a modified version, e.g.,
    `1.4.2-modified`.

- **Proofs**
  * CPC proofs in logics that are not higher-order now treat a `define-fun`
    with arguments as a universally quantified formula that defines the
    function on all inputs, instead of as an equality between the function and
    a lambda. Expanding a definition is justified by instantiating this
    formula.
  * The **Logos** proof checker now supports CPC proofs for inputs with
    `define-fun`. With this, Logos covers all proofs generated by safe
    builds of cvc5.
  * New proof rules have been added to CPC, including a range lemma for
    `ubv_to_int` and new RARE rewrite rules for arithmetic, bit-vectors, sets,
    strings and regular expressions.
  * The theory of bags is now proof-producing, including the reduction of
    `table.project`. Lemmas of the Ackermannization preprocessing pass
    (`--ackermann`) are now proven instead of trusted.
  * Fixes open proofs and unsat cores in incremental mode (#12761, #13091,
    #13116).
  * The current CPC proofs are checkable by Ethos 0.3.0
    (see `./contrib/get-ethos-checker`).

cvc5 1.4.2
==========

- Adds techniques for returning "sat" when the returned candidate model
  happens to satisfy the set of input assertions (`--model-verify`).

- `set.insert` is now a binary operator, where applications with more than two
  arguments are constructed as nested binary applications, e.g.
  `(set.insert a b S)` is constructed as `(set.insert a (set.insert b S))`.
  This impacts the children of such terms when inspected via the API, as well
  as how they are printed.

- The **bit-vector abstraction refinement strategy** (`--bv-abstraction`) now
  also abstracts n-ary multiplications, i.e., `bvmul` with more than two
  arguments, which were previously not abstracted. They are left-associated
  into a chain of binary multiplications, each abstracted separately. (#12935)

- Fixes a **refutation soundness** issue in the bit-vector rewrite rule for
  signed comparisons of multiplications, which was incorrectly applied when
  one operand was zero-extended and the other was sign-extended. (#13039)

- Fixes a **model soundness** issue for arrays indexed by reals, where the
  candidate model values of `to_real` terms had type Int, leading to missed
  care pairs during theory combination. (#13040)

cvc5 1.4.1
==========

- Removed support for LFSC proof output, including the
  `--proof-format-mode=lfsc` option and the `ProofFormat::LFSC` and
  `ProofRule::LFSC_RULE` API enum values.

- Updated the classification of options and commands with respect to
  `--safe-mode`. Options that only set timeouts for internal subsolver calls
  (`--mbqi-check-timeout`, `--sub-cbqi-timeout`, `--sygus-verify-timeout`,
  `--sygus-repair-const-timeout`, `--sygus-expr-miner-check-timeout` and
  `--timeout-core-timeout`) are now common options. Recursive function definitions
  (`define-fun-rec`, `define-funs-rec`) are no longer available in safe mode,
  and pool declarations (`declare-pool`) are now only available in
  unrestricted mode.

- **C API**: Fixed several memory management issues, including dangling
  pointers to names returned by `cvc5_sm_get_named_terms`, input parsers and
  plugins not keeping their solver and symbol manager alive, detached proofs
  not owning the child proofs they export, a missing check for exhausted
  iterators in `cvc5_stats_iter_next`, and plugin checks that return `NULL` or
  do not set the size of the returned array.

- The current CPC proofs are checkable by Ethos 0.2.5
  (see `./contrib/get-ethos-checker`).

cvc5 1.4.0
==========

## New Features

- Added new **abstraction refinement strategy** for abstracting **bit-vector
  arithmetic** operators (`bvmul`, `bvudiv`, `bvurem`), see [Aina Niemetz,
  Mathias Preiner and Yoni Zohar. Scalable Bit-Blasting with Abstractions.
  CAV 2024, Springer, 2024](
  https://doi.org/10.1007/978-3-031-65627-9_9).
  Enable with option `--bv-abstraction`. The minimum bit-width of relevant terms
  to abstract can be configured via option `--bv-abstraction-size`, and the
  per-term budget of value-instantiation refinement lemmas before falling back
  to bit-blasting via option `--bv-abstraction-value-limiter`.
  Right now, this is *not* supported in combination with option
  `--bv-solver=bitblast-internal` (enabling option `--bv-abstraction` has no
  effect).

- **MPFR >= 4.2.1** is now the default **floating-point constant-folding** back
  end (instead of SymFPU). If no suitable system version of MPFR is found, MPFR
  is downloaded and built as part of the cvc5 build. To use SymFPU as the
  back-end, configure the build with `./configure.sh --no-mpfr`.

- Added option `--nl-ext-initial-sign-lemmas` (disabled by default), which
  preemptively adds monomial zero-sign lemmas (`v = 0 => a = 0` for each factor
  `v` of a monomial `a`) before model-based refinement, when the incremental
  linearization solver for non-linear arithmetic is active. This significantly
  reduces run-to-run instability on non-linear integer arithmetic.

- Added **proof support** for `int.pow2`.

- Added support for checking CPC proofs with **Logos**, a proof checker written
  in Lean whose CPC rules are generated from the Eunoia definition in this
  repository. Logos can be installed with `./contrib/get-logos-checker`. Its
  current scope is the CPC fragment used by safe builds of cvc5; expert CPC
  rules and some SMT-LIB input features, including parametric datatypes and
  `define-fun`, are not yet supported. The CPC definition is corroborated by
  Logos only when Logos's own CI passes for the Logos commit pinned by
  `contrib/get-logos-checker`. Note that Logos is a fully functional proof
  checker for CPC proofs, but is not yet optimized for performance. Ethos
  (`./contrib/get-ethos-checker`) remains the recommended proof checker for CPC
  proofs.

## Changes

- **CaDiCaL** is now the **default CDCL(T) SAT solver** for all logics
  (`--sat-solver=cadical`). MiniSat is still selected by default in incremental
  mode, and can always be selected explicitly via `--sat-solver=minisat`.
  Option `--sat-solver` is now listed among the most commonly-used options in
  `--help`.

- Option `--cegqi-midpoint` is now **enabled by default**, and is now an expert
  option. Counterexample-based quantifier instantiation now chooses
  substitutions based on midpoints of lower and upper bounds instead of using
  virtual term substitution (VTS). VTS has no proof support and had soundness
  issues in the presence of nested quantified formulas, and can no longer be
  enabled in safe and stable mode. Note that this may lead to slightly worse
  performance on purely arithmetic quantified logics, e.g. `LIA` and `LRA`.

- Arithmetic equalities are **no longer fully normalized** by the rewriter. An
  equality `a = b` now rewrites to one of `true`, `false`, `a = b` or `b = a`
  for rewritten `a` and `b`, i.e., the rewriter no longer changes the terms an
  equality ranges over. This matches the behavior of all other theories and
  fixes issues related to theory combination.

- We now eagerly expand applications of `distinct` having at most 10 children.
  A further option `--distinct-elim-threshold=N` is added to eliminate
  `distinct` constraints having up to `N` children (where `0` indicates no
  limit). Note that since the rewriter already eliminates applications of
  `distinct` with at most 10 children, values `1` to `10` have no effect.

- Removed the expert option `--uf-ss-fair-monotone`.

- Options `--approx-branch-depth` and `--replay-early-close-depth` are now
  range checked.

- Node identifiers are now assigned deterministically, which makes the behavior
  and output of cvc5 reproducible across runs.

- With `--use-portfolio`, leftover workers and their timeout processes are now
  terminated once a job has solved the problem, and the parent ends of their
  pipes are closed. Previously, a caller that pipes the output of cvc5 could
  block for the remainder of the time limit after `sat`/`unsat` was printed.

- Fixes a **refutation soundness** issue in the abstraction refinement for
  conversions between floating-point numbers and reals. Where refinement can no
  longer make progress, cvc5 now answers `unknown` instead of returning an
  unsound result.

- Fixes a **model soundness** issue when using `--finite-model-find` together
  with `--sort-inference`, where monotonicity was computed on inferred subsorts
  instead of on the original sorts.

- Fixes issues where regular expression inclusion was not in sync with regular
  expression membership checks.

- Fixes issues related to the theory of sets with cardinality in the presence of
  the universe set.

- Further bug fixes, including: missing side conditions for four bit-vector RARE
  rewrite rules; normalization of negative right-hand sides in the bit-vector
  Gaussian elimination preprocessing pass; unbounded expansion of
  associative-commutative bit-vector operators; elimination of subtypes in input
  function definitions; function definitions that depend on the user context;
  stale skolem information from ITE removal; handling of the `reset` command;
  detection of resource limits in the propositional engine; and a crash of the
  interactive shell when the environment variable `HOME` is unset.

- **API**
  * Objects created via the C++, Java and Python APIs (sorts, terms, proofs,
    ...) now keep the term manager that created them alive, and remain valid
    even after that term manager has gone out of scope. As a consequence, one
    public signature changed, the constructor of `cvc5::Term::const_iterator`.
  * The documented arity of `Kind::INST_NO_PATTERN` is corrected to `1`. This
    kind specifies a single term that should not be used as a pattern for
    quantifier instantiation (it never accepted a list of terms).
  * Added `SkolemId::STRINGS_REPLACE_RE_ALL_RESULT` for intermediate results of
    `str.replace_re_all` applications, which were previously represented by
    `SkolemId::STRINGS_REPLACE_ALL_RESULT`. The latter now has three skolem
    indices (the string or sequence to process, the string or sequence to
    replace, and the replacement) instead of one. Corrected the documented
    definitions of `SkolemId::STRINGS_ITOS_RESULT` and
    `SkolemId::STRINGS_STOI_RESULT`.
  * Added `ProofRule::ARITH_POW2_INIT`, `ProofRule::ARITH_POW2_MONOTONE`,
    `ProofRule::ARITH_POW2_DIV0` and `ProofRule::ARITH_POW2_LOWER_BOUND`.
  * The proof rules for finite fields were reworked. Added
    `ProofRule::FF_POLY_NORM`, `ProofRule::FF_POLY_NORM_EQ`,
    `ProofRule::FF_POLY_COMBINATION`, `ProofRule::MACRO_FF_POLY_COMBINATION` and
    `ProofRule::FF_DISEQ`; removed `ProofRule::FF_IDEAL_ZERO`,
    `ProofRule::FF_IDEAL_REDUCE_DOWN`, `ProofRule::FF_IDEAL_REDUCE_UP`,
    `ProofRule::FF_IDEAL_SPOLY` and `ProofRule::FF_IDEAL_MONIC`.
  * Added `ProofRewriteRule::RE_LOOP_STAR`. Renamed
    `ProofRewriteRule::RE_CONCAT_STAR_SUBSUME1` and
    `ProofRewriteRule::RE_CONCAT_STAR_SUBSUME2` to
    `ProofRewriteRule::RE_CONCAT_STAR_NULLABLE1` and
    `ProofRewriteRule::RE_CONCAT_STAR_NULLABLE2`.
  * **C API**
      + Objects created via the C API (sorts, terms, proofs, statistics, ...)
        now keep their term manager alive and remain valid after
        `cvc5_term_manager_delete()` and `cvc5_delete()` have been called,
        until they are released via the corresponding `cvc5_*_release()`
        function. Results and synthesis results, proofs and grammars are still
        released together with the solver that created them, but now outlive it
        if a reference to them is kept via the corresponding `cvc5_*_copy()`
        function. This matches the lifetime guarantees of the C++ API. As a
        consequence, deleting a term manager no longer frees objects that have
        not been released. To free all managed objects at once, call
        `cvc5_term_manager_release()` before `cvc5_term_manager_delete()`.
      + Analogously, commands created via `cvc5_parser_next_command()` now keep
        their parser alive and remain valid after `cvc5_parser_delete()`, until
        they are released via the new function `cvc5_cmd_release()`. To free
        all commands at once, call `cvc5_parser_release()` before
        `cvc5_parser_delete()`.
      + Input parsers created via `cvc5_parser_new()` now keep their solver and
        symbol manager alive and remain usable after `cvc5_delete()` and
        `cvc5_symbol_manager_delete()` have been called. Previously, deleting
        the solver or symbol manager while a parser was still held left the
        parser with dangling pointers, and the next parse call crashed. Parser,
        solver, symbol manager and term manager can now be deleted in any
        order. As a consequence, `cvc5_delete()` no longer frees the solver
        while any of its input parsers is still alive, and passing `NULL` to
        `cvc5_delete()` now records an error instead of being a no-op, as for
        all other `cvc5_*_delete()` functions.
      + `cvc5_parser_get_solver()` is now exported. It was missing the
        `CVC5_EXPORT` marker and was thus not callable from outside the
        library in builds with hidden symbol visibility.
      + Added functions `cvc5_stat_copy()`, `cvc5_stat_release()`,
        `cvc5_stats_copy()`, `cvc5_stats_release()`, `cvc5_cmd_copy()` and
        `cvc5_cmd_release()`. Statistics and command objects are now reference
        counted like all other objects of the C API.
      + The C API no longer terminates the process when an error occurs.
        Instead of printing to stderr and calling `exit()`, C API functions now
        record the error in thread-local state and return a default value
        (e.g., `NULL`, `false`, or `0`). Callers can query the error via the
        new functions `cvc5_has_error()` and `cvc5_get_error_message()`, and
        clear it via `cvc5_reset_error()`. The error state is reset at the
        start of the next C API call that can raise an error.
        **Note**: this is a breaking change. Code that relied on cvc5 aborting
        on error will now silently continue with a default value.
  * **Java API**
      + Classes `Pair`, `Triplet`, `Solver`, `SymbolManager` and `TermManager`
        now override `hashCode()` consistently with `equals()`. Previously,
        equal instances had distinct identity hash codes, so that, e.g., equal
        `Pair` objects (as returned by `Solver.getTimeoutCore()`) could not be
        looked up in a `HashMap` or deduplicated by a `HashSet`. Further, the
        JNI implementations of `hashCode()` no longer truncate the 64-bit hash
        of the underlying C++ object to a 32-bit `int`.

- **Proofs**
  * CPC proofs now always end with a `step` command. Previously, when `false`
    was directly an input assertion, the proof would instead end with an
    `assume` command.
  * CPC proofs no longer use mixed arithmetic for `to_real`.
  * Numerous updates and fixes to the CPC proof signature, including making the
    definitions of bit-blasting, bit-vector overflow operators, arithmetic
    bit-vector conversions and string flat forms structurally recursive, marking
    index arguments as `:opaque`, and changing `set.insert` to take a typed list
    instead of a list.
  * Fixes cases of open SAT proofs, and fixes CaDiCaL proofs for resolution
    steps with a single premise.
  * Fixes a possible cyclic proof and several incomplete proofs for the theory
    of datatypes.
  * The current CPC proofs are checkable by Ethos 0.2.4
    (see `./contrib/get-ethos-checker`).

- **Build**
  * The `configure.sh` script now **requires a build type** to be given as its
    first argument. The build types `production`, `safe-mode` and `stable-mode`
    are renamed to `unrestricted`, `safe` and `stable`, respectively. Note that
    the previous names are rejected with an error rather than silently mapped to
    the new ones, and that at most one build type may be given.
  * Added `configure.sh` options `--ccache` (use ccache to speed up rebuilds)
    and `--slow-tests` (enable slow, exhaustive unit tests).
  * Updated SymFPU to version 1.2.0, which is now tracked from the upstream
    `main` branch (related issues: #7858, #9697).
  * Updated CoCoALib to version 0.99850. CoCoALib now also builds with non-GNU
    coreutils.
  * The minimum required version of GTest is now checked, and a downloaded GTest
    is installed into `CMAKE_INSTALL_LIBDIR`. The install directory of dependent
    projects is now set explicitly, which fixes builds with install prefixes
    such as `--prefix=/`.
  * LibPoly is now linked statically on Windows, and build triplet detection is
    fixed for Windows on ARM.

- Fixes two bugs in the coverings solver:
  + Zero coefficients were being used to break the loop that collects relevant
    coefficients for the projections, when they should have been ignored. (#12926)
  + Nullified polynomials were being ignored, even though they invalidate the
    guarantees expected by the algorithm. We now detect nullified polynomials and,
    in such cases, restart the coverings solver with the variables in reverse
    order, in an attempt to avoid nullification. If there is still some nullified
    polynomial, we give up. (#12927)

cvc5 1.3.4
==========

## Changes

- We now require GCC >= 10 and Clang >= 12.
- Update SymFPU. Issue with divider encoding now fixed in SymFPU (related
  issues: #9505, #11139, #12335).
- Fixes parsing issues related to unchecked overflowing of indexed
  bit-vector operators. This impacts bit-vector operators having width
  that is greater than or equal to `2^32`.
- Fixes a bug where the character code point `\u{30000}` was incorrectly
  treated as a valid code point.
- Fixes a parsing bug with option `--parse-skolem-definitions`.
- Fixes a soundness bug in the `--learned-rewrite` preprocessing pass.
- We now allow using option `--solve-bv-as-int` with quantifiers, even if the
  quantified variables occur under UFs.
- Fixes an issue where the parser would abort prematurely when `get-value` was
  called after an unsat response when uninterpreted sorts are present.
- Fixes issues related to theory combination with arrays and non-linear
  arithmetic.
- Added full proof support in CaDiCaL, meaning `--sat-solver=cadical` can now be
  used in combination with proofs `--produce-proofs`.
- Improved proof support for Alethe: full translation for CPC fragment for
  logics in AUFNIRA.
- Minor updates and fixes to the CPC proof signature. The current CPC proofs are
  checkable by Ethos 0.2.3 (`./contrib/get-ethos-checker`).

cvc5 1.3.3
==========

## Changes

- Fixes a bug with `get-assertions` which cleared the previous solving state.
- We now use a lazy approach for handling `distinct` constraints.
- Minor improvement to the strategy used for non-linear arithmetic when both
  incremental linearization and cylindrical algebraic coverings are used in
  combination.
- Fixes the SyGuS solver for corner cases of unconstrained queries.


cvc5 1.3.2
==========

## Changes

- Fixes a bug related to variable elimination for quantified formulas that have
  variable shadowing.
- We now use a more efficient version of resolution by default in CPC proofs
  (proof rule `CHAIN_M_RESOLUTION`) for representing SAT proofs from Minisat.
- CPC proofs now have no mixed arithmetic by default.
- Updates to the linear and non-linear arithmetic solver, including a new
  lemma schema for multiplication (`--nl-ext-flatten-mon`), as well as
  minor improvements to the Diophantine Equation solver.
- Minor updates and fixes to the CPC proof signature. The current CPC proofs are
  checkable by Ethos 0.2.2 (`./contrib/get-ethos-checker`).

cvc5 1.3.1
==========

## Changes

- **API**
  * The C++ methods `Term TermManager::mkString(const std::wstring& s)` and
    `std::wstring Term::getStringValue()` are now deprecated in favor of
    the new methods `Term TermManager::mkString(const std::u32string& s)` and
    `std::u32string Term::getU32StringValue()` which use `std::u32string`
    to represent Unicode strings instead of `std::wstring`.
    Unlike `std::wstring`, whose character type `wchar_t` is 16 bits on
    Windows and 32 bits on Linux and macOS, the character type of
    `std::u32string`, `char32_t`, is guaranteed to be at least 32 bits on
    all platforms.
    Similarly, the C API functions `cvc5_mk_string_from_wchar` and
    `cvc5_term_get_string_value` are now deprecated in favor of
    the new functions `cvc5_mk_string_from_char32` and
    `cvc5_term_get_u32string_value`.
- A build configuration `stable-mode` is available via our configure script.
  Similar to the build configuration `safe-mode`, this configuration guards
  against all cvc5 features that are not robust, but in constrast it does not
  guarantee full proof and model support.
- Minor updates to the CPC proof signature. The current CPC proofs are checkable
  by Ethos 0.2.1 (`./contrib/get-ethos-checker`).

cvc5 1.3.0
==========

## New Features

- A build configuration `safe-mode` is available via our configure script
  which guards all cvc5 features that are either not robust or do not have
  full proof and model support. It is also possible to guard against these
  features using the command line option `--safe-mode=safe`. The definition
  of what is allowable in safe mode coincides with our fuzzing guidelines,
  see https://github.com/cvc5/cvc5/wiki/Fuzzing-cvc5.
- We have significantly increased coverage of proofs in the Cooperating Proof
  Calculus (CPC) proof format. In particular, we expect that CPC proofs are
  complete for *all* theories and features allowed in safe mode. These proofs
  may be obtained by the `(get-proof)` SMT-LIB command, or via the API using
  the method `Solver::getProof`, and are checkable by Ethos 0.2.0
  (`./contrib/get-ethos-checker`).
- We now support the SMT-LIB version 2.7 standard syntax for arithmetic
  bit-vector conversion functions whose smt2 syntax is `int_to_bv`, `ubv_to_int`
  and `sbv_to_int`. The first maps to the existing kind `Kind::INT_TO_BITVECTOR`.
  The kinds `Kind::BITVECTOR_UBV_TO_INT` and `Kind::BITVECTOR_SBV_TO_INT`
  are added to the API for the latter two. Note the syntax `int2bv` and `bv2nat`
  as well as the kind `Kind::BITVECTOR_TO_NAT` are now deprecated.

## Changes

- Bumped CaDiCaL to version 2.1.3.
- The proof granularity is now `dsl-rewrite` by default. The regression test
  `make regress-dsl-proof` is deleted and is now equivalent to
  `make regress-proof`.
- Following the SMT-LIB standard, we now print parentheses around all proof
  outputs.
- The option `--safe-options` is renamed to `--safe-mode=safe`. We additionally
  support the option `--safe-mode=stable`, which disables experimental
  features but does not insist on complete proofs or models.
- The quantifier instatiation strategy `--mbqi-fast-sygus` has been renamed to
  `--mbqi-enum`.
- **API**
  + Added support for multiple `TermManager` instances within the same thread and
    across threads. Previously, all `TermManager` objects in a thread shared
    a single memory reference and could not be shared across threads.
    Instances can now be shared across threads, but they are not thread-safe and
    must be protected from concurrent access.


cvc5 1.2.1
==========

## New Features

- Updates to the `cpc` proof signature. The 0.1.1 release of Ethos can check
  proofs generated by this version of cvc5 (`./contrib/get-ethos-checker`).

- Increased coverage for proofs, in particular for theories allowed by
  `--safe-options`.

- Added support for `SymbolManager::getNamedTerms()` to retrieve the set of
  terms that have been given names by the SMT-LIB attribute `:named`.

- Added option `--parsing-mode` to allow configuration of both more strict but
  also more lenient parsing than default. Already existing option
  `--strict-parsing` is an alias `--parsing-mode=strict`.
  Parsing symbols that start with `.` or `@` (used for internally freshly
  introduced symbols) in lenient parsing mode (`--parsing-mode=lenient`).

## Changes

- The option `--safe-options` now **disables experimental** theories and their
  extensions in cvc5. This includes the theory of bags, the theory of finite
  fields, the theory of separation logic, higher-order extensions to the theory
  of equality, as well as extensions of the theory of arithmetic for
  transcendental functions, integer-and, and power functions, and the theory of
  arrays for constant arrays. These theories are still enabled by default and
  further more can be used in combination with safe options by the options e.g.
  `--arith-exp` **prior** to setting `--safe-options`.

- Renamed the flag `--sets-ext` to `--sets-exp`, which enables non-standard
  extensions of the sets theory.

- Fixed a soundness bug in the solver for `set.filter`.

- When printing with tags `-o pre-asserts` or `-o post-asserts`, by default we
  now ensure that declarations are printed in a deterministic order.

- Bumped CaDiCaL to version 2.0.0.


cvc5 1.2.0
==========

## New Features

- New **C API**, implemented as a thin wrapper around the C++ API.
   - Documentation: https://cvc5.github.io/docs-ci/docs-main/api/c/c.html
   - Examples: https://github.com/cvc5/cvc5/tree/main/examples/api/c

- Exposed creation and maintenance of **Skolem functions** to the API. Skolem
  functions are symbols that are internally introduced by cvc5 during solving.
  They are formalized via an identifier (see
  https://cvc5.github.io/docs-ci/docs-main/skolem-ids.html for details) as well
  as a (possibly empty) set of indices.
  + The **API** methods `Term::isSkolem()`, `Term::getSkolemId()`, and
    `Term::getSkolemIndices()`may now be used to identify terms corresponding
    to skolems.

- We now export kinds `BITVECTOR_FROM_BOOLS`, `BITVECTOR_BIT`, `DIVISION_TOTAL`,
  `INTS_DIVISION_TOTAL`, `INTS_MODULUS_TOTAL` which may appear in terms
  resulting from simplification or terms appearing in proofs.

- Proof rules corresponding to rewrite rules are now exported in the API via
  the enum `ProofRewriteRule`.

- A new `Plugin` class is available in our API. This class allows a user
  to be notified when SAT clauses or theory lemmas are learned internally
  by cvc5. The plugin class also contains a callback for the user to introduce
  new learned clauses into the state of cvc5 during solving.

- Added a new strategy `--mbqi-fast-sygus` (disabled by default) for **quantifier
  instantiation** which uses SyGuS enumeration to augment instantiations from
  model-based quantifier instantiation.

## Changes

- We now require CMake >= 3.16.

- **API**
  All APIs have been refactored to expose a TermManager to the API. A term
  manager manages creation and maintenance of all terms and sorts (across
  potentially several solver instances within a thread).
  Corresponding functions that were previously associated with a solver
  instance and are now associated with a term manager are now deprecated
  and will be removed in a future release.
  * Python:
    - Constructor `SymbolManager(Solver)` is now deprecated and replaced
      by `SymbolManager(TermManager)`.
  * Pythonic:
    - Unsat cores and proofs are now available via the `Solver` methods
      `unsat_core()` and `proof()`, respectively.

- The default proof format of cvc5 has been renamed to the
  **Cooperating Proof Calculus (CPC) proof format**. This proof format coincides
  with proof objects in our API.
  * **API**
    + The option `--proof-format=cpc` prints proofs in the CPC format.
      This option is now enabled by default.
  * The **Ethos** proof checker is available, which can check proofs in this
    format. In particular, the 0.1.0 release of Ethos can check proofs generated
    by this version of cvc5. This checker is the second generation of the
    AletheLF checker (`alfc`). Ethos inherits the code base of alfc and is based
    on a logical framework called **Eunoia** (formerly called AletheLF).
    See https://github.com/cvc5/ethos for more details. Note that the
    development version of Ethos is available for download via the script
    `./contrib/get-ethos-checker`, which will be kept in sync with further
    development versions of cvc5.
  * The rules of this format have been formalized in Eunoia and are available
    in the cvc5 repository under the directory `./proofs/eo/cpc/`.

- The semantics of `SQRT` was changed to assume the result is positive.

- Fixed a bug involving how sequence terms are printed in model values.


cvc5 1.1.2
==========

## New Features

- Added support for **nullable** sorts and lift operator to the theory of
  **datatypes**.

- Added a new strategy `--sub-cbqi` (disabled by default) for **quantifier
  instantiation** which uses subsolvers to compute unsat cores of instantiations
  that are used in proofs of unsatisfiability.

- Add support for the kind `BITVECTOR_NEGO` corresponding to bitvector
  negation overflow detection.

## Changes

- SAT clauses are no longer marked as removable in MiniSat. This change
  **improves performance** overall on quantifier-free logics with arithmetic and
  strings.
- **API**
  * Functions `kindToString(Kind)` and `sortKindToString(SortKind)` are now
    deprecated and replaced by `std::to_string(Kind)` and
    `std::to_string(SortKind)`. They will be removed in the next minor release.
- Minor changes to the output format for proofs. Proofs in the AletheLF
  proof format generated by cvc5 now correspond directly to their representation
  in proof objects obtained in via the API (the `Proof` class). Moreover,
  proofs now use SMT-LIB compliant syntax for quantified formulas and unary
  arithmetic negation.
- The option `--safe-options` now disallows cases where more than one regular
  option is used.
- Fixes the parsing of `define-fun-rec` and `define-funs-rec` in interactive
  mode.
- Renamed `bag.duplicate_removal` to `bag.setof`.
- Improvements to handling of constant production rules (`Constant`) in SyGuS
  grammars.

cvc5 1.1.1
==========

## New Features

- Added support for **forward declarations** (feature `:fwd-decls`) in **SyGuS**
  inputs. This allows functions-to-synthesize to include previous
  functions-to-synthesize in their grammars. This feature is enabled by default
  for all SyGuS inputs.

## Changes

- Fixed a bug when piping input from stdin, which caused cvc5 to have degraded
  performance. This bug could also cause cvc5 to throw spurious parser errors.


cvc5 1.1.0
==========

## New Features

- **API**
  * The **signature** of functions `Solver::mkFiniteFieldSort(const std::string&)`
    and `Solver::mkFiniteFieldElem(const std::string&, const Sort&)` is now
    extended with an additional (optional) parameter to
    `Solver::mkFiniteFieldSort(const std::string& size, uint32_t base)` and
    `Solver::mkFiniteFieldElem(const string& value, const Sort& sort, uint32_t base)`
    to configure the base of the string representation of the given string
    parameters.
  * A **new API for proofs** is available. The new `Proof` class represents a node
    of the proof tree. Function
    `Solver::getProof(modes::ProofComponent c = modes::ProofComponent::FULL)`
    returns the root proof nodes of a proof component as a vector. Function
    `Solver::proofToString(std::vector<Proof> proof, modes::ProofFormat format, modes::ProofComponent component)`
    can be used to print proof components to a string with a specified proof
    format.
  * Added support for **parsing** inputs from file, string, or input stream. We
    provide an `InputParser`, `SymbolManager`, and `Command` class for reading
    inputs (see `include/cvc5_parser.h`). Example use cases of these classes
    are available at https://cvc5.github.io/docs/cvc5-1.1.1/examples/parser.html
    and https://cvc5.github.io/docs/cvc5-1.1.1/examples/parser_sym_manager.html.
    These interfaces are also available in the Java and Python APIs.
  * Added a variant of **timeout cores** that accepts a set of assumptions. This
    is available via the API method `Solver::getTimeoutCoreAssuming` or the
    SMT-LIB command `get-timeout-core-assuming`, which accept a list of
    formulas to assume, while all current assertions are implicitly included
    in the core.
  * Added new method `Solver::getUnsatCoreLemmas` which returns the set of
    theory lemmas that were relevant to showing the last query was
    unsatisfiable. This is also avialable via the SMT-LIB command
    `get-unsat-core-lemmas`.

- Support for the **AletheLF (ALF) proof format**. This format combines the
  strengths of the Alethe and LFSC proof formats, namely it borrows much of the
  syntax of Alethe, while being based on a logical framework like LFSC.
  * **API**
    + The option `--proof-format=alf` prints proofs in the AletheLF format.
      This option is enabled by default.
  * The ALF proof checker (alfc) is available for download via the script
    `./contrib/get-alf-checker`.

- **CaDiCaL** is now integrated via the IPASIR-UP interface as **CDCL(T) SAT
  solver**. The CDCL(T) SAT solver can be configured via option `--sat-solver`.
  Currently, MiniSat is still default. Note that CaDiCaL cannot be used as the
  CDCL(T) SAT engine when proof production is enabled. In that case, option
  `--sat-solver` will default back to MiniSat.

## Changes

- Various bug fixes.


cvc5 1.0.9
==========

Note: This is a pre-release version for the upcoming version 1.1.0.

## New Features

- **API**
  + Added the ability to query the logic that has been set in the solver via
    `Solver::isLogicSet` and `Solver::getLogic`.

## Changes

- **SMT-LIB**
  * The syntax for 0-ary tuples has been changed for the purposes of
    disambiguation. The new syntax for 0-ary tuple sort is `UnitTuple` whose
    0-ary constructor is `tuple.unit` (the previous syntax had overloaded
    `Tuple` and `tuple`, with no arguments).


cvc5 1.0.8
==========

Note: This is a pre-release version for the upcoming version 1.1.0.

## Changes

- **API**
  + C++ enums are now enum classes
  + Added argument `fresh` to `Solver::declareFun` which distinguishes whether
    the solver should construct a new term or (when applicable) return a
    term constructed with the same name and sort. An analogous flag is added
    to `Solver::declareSort`. The option `--fresh-declarations` determines
    whether the parser constructs fresh terms and sorts for each declaration
    (true by default, which matches the previous behavior).


cvc5 1.0.7
==========

## Changes

- Various bug fixes

cvc5 1.0.6
==========

## New Features

- **API**
  + New API function `Solver::mkFloatingPoint(const Term& sign, const Term& exp, const Term& sig)`,
  returns a floating-point value from the three IEEE-754 bit-vector value.
  + Added support for querying the values of real algebraic numbers in the API.
    In particular, the methods
    `Term::isRealAlgebraicNumber()`,
    `Term::getRealAlgebraicNumberDefiningPolynomial()`,
    `Term::getRealAlgebraicNumberLowerBound()`, and
    `Term::getRealAlgebraicNumberUpperBound()` may now be used to query the
    contents of terms corresponding to real algebraic numbers.

- Support for timeout cores
  * **API**
    + New API function `Solver::getTimeoutCore()` when applicable returns a
      subset of the current assertions that cause the solver to timeout without
      a provided timeout (option `--timeout-core-timeout`).
  * **SMT-LIB**
    + New command `(get-timeout-core)` which invokes the above method.

- Support for new interfaces to the SyGuS solver.
  * **API**
    + New API function `Solver::findSynth` which takes an identifier specifying
      a target term to synthesize and (optionally) a grammar. This method can
      be used to directly enumerate terms in a provided grammar
      (`FindSynthTarget::ENUM`), or as a way of finding other terms of interest,
      e.g,. a rewrite rule that is applicable to the current set of assertions
      (`FindSynthTarget::REWRITE_INPUT`).
    + New API function `Solver::findSynthNext` which gets the next term in the
      enumeration.
  * **SMT-LIB**
    + New commands `find-synth` and `find-synth-next` which invoke the above
      methods.

## Changes

- Removed support for the ANTLR parser and parsing for the TPTP language.
      components.
- **API**
  + Simplified the `Solver::mkTuple` method. The sorts of the elements no longer
    need to be provided.
  + Option `--print-unsat-cores-full` has been renamed to `--print-cores-full`.
    Setting this option to true will print all assertions in the unsat core,
    regardless of whether they are named. This option also impacts how timeout
    cores are printed.
  + Removed API support for the deprecated SyGuS 2.0 command `Solver::synthInv`.
    This method is equivalent to `Solver::synthFun` with a Boolean range sort.


cvc5 1.0.5
==========

## New Features

- A new (hand-written) parser is available and enabled by default.
  * **Note**: the previous parser can be enabled using command line options
    `--no-flex-parser --no-stdin-input-per-line`. These options will be
    available until version 1.1 is released.


cvc5 1.0.4
==========

## New Features

- Support for the theory of (prime-order) **finite fields**:
  * Sorts are created with
    * C++: `Solver::makeFiniteFieldSort`
    * SMT-LIB: `(_ FiniteField P)` for prime order `P`
  * Constants are created with
    * C++: `Solver::makeFiniteFieldElem`
    * SMT-LIB: `(as ffN F)` for integer `N` and field sort `F`
  * The operators are multiplication, addition and negation
    * C++: kinds `FF_MUL`, `FF_ADD`, and `FF_NEG`
    * SMT-LIB: operators `ff.mul`, `ff.add`, and `ff.neg`
  * The only predicate is equality


cvc5 1.0.3
==========

## New Features

- **API**
  * New API function `Solver::getVersion()`, returns a string representation
    of the solver version.
- Support for **bit-vector overflow** detection operators:
  * `BITVECTOR_UADDO` unsigned addition overflow detection
  * `BITVECTOR_SADDO` signed addition overflow detection
  * `BITVECTOR_UMULO` unsigned multiplication overflow detection
  * `BITVECTOR_SMULO` signed multiplication overflow detection
  * `BITVECTOR_USUBO` unsigned subtraction overflow detection
  * `BITVECTOR_SSUBO` signed subtraction overflow detection
  * `BITVECTOR_SDIVO` signed division overflow detection
- Support for **Web Assembly** compilation using Emscripten.

## Changes

- The (non-standard) operators `BITVECTOR_TO_NAT` and `INT_TO_BITVECTOR` now
  belong to the UF theory. A logic that includes UF is required to use them.
- The sort for (non-standard) bit-vector operators `BITVECTOR_REDAND` and
  `BITVECTOR_REDOR` is now `(_ BitVec 1)` (was Boolean), following the
  definition of reduction operators in Verilog (their origin).
- Reenable functionality that allows `(get-model)` commands after answering
  `unknown` when `:produce-models` is set to `true`. Note that there is no
  guarantee that building a model succeeds in this case.


cvc5 1.0.2
==========

## Changes

- **API**
  * Previously, it was not possible to share Sort, Term, Op, Grammar and
    datatype objects between Solver instances. This is now allowed for solvers
    that belong to the same thread.


cvc5 1.0.1
==========

## New Features

- Support for cross-compiling an **ARM** binary of cvc5 on x86 macOS.
- Support for declaring **oracle functions** in the API via the method
  `declareOracleFun`. This allows users to declare functions whose semantics
  are associated with a provided executable implementation.

## Changes

- Removed support for non-standard `declare-funs`, `declare-consts`, and
  `declare-sorts` commands.
- The kind for integer constants is now `CONST_INTEGER`, while real constants
  continue to have kind `CONST_RATIONAL`.
- Type rules for (dis)equality and if-then-else no longer allow mixing
  integers and reals. Type rules for other operators like `APPLY_UF` now
  require their arguments to match the type of the function being applied, and
  do not assume integer/real subtyping.
- The API method `mkTuple` no longer supports casting integers to reals when
  constructing tuples.


cvc5 1.0
=========

## Website

https://cvc5.github.io

## Documentation

https://cvc5.github.io/docs

## System Description
**cvc5: A Versatile and Industrial-Strength SMT Solver.**  
Barbosa H., Barrett C., Brain M., Kremer G., Lachnitt H., Mann M., Mohamed A.,
Mohamed M., Niemetz A., Nötzli A., Ozdemir A., Preiner M., Reynolds A., Sheng
Y., Tinelli C., and Zohar Y., TACAS 2022.
[http://dx.doi.org/10.1007/978-3-030-99524-9_24](http://dx.doi.org/10.1007/978-3-030-99524-9_24)

## New Features

### Streamlined C++ API

Documentation: https://cvc5.github.io/docs/latest/api/cpp/cpp.html

### Two new Python language bindings

- Base module: Feature complete with C++ API
- Pythonic module: A pythonic wrapper around the base module
- Documentation: https://cvc5.github.io/docs/latest/api/python/python.html

### New Java language bindings

Documentation: https://cvc5.github.io/docs/latest/api/java/java.html

### Theory of Bags (Multisets)

A new theory of bags, which are collections that allow duplicates. It
supports basic operators like union disjoint, union max, intersection,
difference subtract, difference remove, duplicate removal, and multiplicity
of an element in a bag.

### Theory of Sequences
- A new parametric theory of sequences whose syntax is compatible with the
  syntax for sequences used by Z3.
- A new array-inspired procedure (option `--seq-array`).

### Arithmetic

Nonlinear real arithmetic is now solved using a new solver based on
cylindrical algebraic coverings. Includes full support for non-rational
models and a number of options `--nl-cov-*` for, e.g., different projection
operators, Lazard's lifting or variable elimination.
The new solver requires the libpoly library, and Lazard's lifting
additionally requires CoCoALib.

### Arrays

Added support for an `eqrange` predicate. `(eqrange a b i j)` is true
if arrays `a` and `b` are equal on all indices within indices `i` and `j`.

### Bit-vectors
- New bit-vector solver with CaDiCaL as default SAT back-end.
- New approach for solving bit-vectors as integers (option `--solve-bv-as-int`).

### Datatypes
Support for generic datatype updaters `((_ update s) t u)` which replaces
the field specified by selector `s` of `t` by the value `u`.

### Integers

- Support for an integer operator `(_ iand n)` that returns the bitwise `and`
  of two integers, seen as integers modulo n.
- Support for an integer operator `int.pow2`, used as `(int.pow2 x)` which
  represents 2 to the power of x.

### Quantifiers
- Improved support for enumerative instantiation (option `--enum-inst`).
- SyGuS-based quantifier instantiation (option `--sygus-inst`).

### Strings

- Improved performance using new techniques, including model-based
  reductions, eager context-dependent simplification, and equality-based
  conflict finding.
- Support for `str.indexof_re(s, r, n)`, which returns the index of the first
  occurrence of a regular expression `r` in a string `s` after index `n` or
  -1 if `r` does not match a substring after `n`.

### Proofs

- Documentation available at:
  https://cvc5.github.io/docs/latest/proofs/proofs.html
- When used after an unsatisfiable response to `checkSat`, `getProof`
  returns a representation of the refutation proof for the current set of
  assertions (get-proof in SMT-LIB).
- Preliminary support for translations to external proof formats LFSC and Alethe.

### Difficulty Estimation

The API method `getDifficulty` returns a map from asserted formulas to
integers which estimates how much that formula contributed to the
difficulty of the overall problem (`get-difficulty` in SMT-LIB).

### Learned Literals

The API method `getLearnedLiterals` gets a list of literals that are
entailed by the current set of assertions that were learned during solving
(`get-learned-literals` in SMT-LIB).

### Abduction and Interpolation

- The API method `getAbduct` can be used to find an abduct for the current set
  of assertions and provided goal (get-abduct in SMT-LIB). Optionally, a
  SyGuS grammar can be provided to restrict the shape of possible abducts.
  If using the text inferace, the grammar may be provided using the same
  syntax for grammars as in SyGuS IF format.
- The API method `getInterpolant` can be used to find an interpolant for the
  current set of assertions and provided goal (get-interpolant in SMT-LIB).
  Like abduction, grammars may be provided to restrict the shape of
  interpolants.

### Support for Incremental Synthesis Queries

- The core SyGuS solver now supports getting multiple solutions for a
  synthesis conjecture via the API. The method `checkSynthNext` finds the
  next SyGuS solution to the current set of SyGuS constraints
  (`check-synth-next` in SyGuS IF).
- `getAbductNext` finds the next abduct for the current set of
  assertions and provided goal (`get-abduct-next` in SMT-LIB).
- `getInterpolantNext` finds the next interpolant for the current set of
  assertions and provided goal (`get-interpolant-next` in SMT-LIB).

### Pool-based Quantifier Instantiation

- The API method `declarePool` declares symbol sets of terms called pools
  (`declare-pool` in SMT-LIB).
- Pools can be used in annotations of quantified formulas for fine grained
  control over quantifier instantiations (`:inst-pool`, `:inst-add-to-pool`,
  `:skolem-add-to-pool` in SMT-LIB).

### Diagnostic Outputs

The option `-o TAG` can be used to enable a class of useful diagnostic
information, such as the state of the input formula before and after
pre-preprocessing, quantifier instantiations, literals learned
during solving, among others. For SyGuS problems, it can be used to
show candidate solutions and grammars that the solver has generated.

### Unsat cores
- Production modes based on the new proof infrastructure
  (`--unsat-cores-mode=sat-proof`) and on the solving-under-assumption
  feature of Minisat (`--unsat-cores-mode=assumptions`). The mode based on
  SAT assumptions + preprocessing proofs is the new default.
- Computing minimal unsat cores (option `--minimal-unsat-cores`).

### Blocking Models
- The API method `blockModels` can be used to block the current model using
  various policies for how to exclude the values of terms (`block-model` in
  SMT-LIB).
- The API method `blockModelValues` can be used to block the current model
  for a provided set of terms (`block-model-values` in SMT-LIB).

### Model Cores
- The API method `isModelCoreSymbol` can be used to query whether the value
  for a symbol was critical to whether the model satisfies the current set of
  assertions.
- Models can be limited to show only model core symbols (option `--model-cores`).

## Changes

* CaDiCaL and SymFPU are now required dependencies. CaDiCaL 1.4.1 is now the
  version used by default.
* Options have been extensively refactored, please refer to the cvc5
  documentation for further information.
* Removed support for the CVC language.
* SyGuS: Removed support for SyGuS-IF 1.0.
* Removed support for the (non-standard) `define` command.
* Removed the legacy API along with the Java and Python bindings for it.
* Interactive shell: the GPL-licensed Readline library has been replaced the
  BSD-licensed Editline. Compiling with `--best` now enables Editline, instead
  of Readline. Without selecting optional GPL components, Editline-enabled cvc5
  builds will be BSD licensed.
* The `competition` build type includes the dependencies used for SMT-COMP by
  default. Note that this makes this build type produce GPL-licensed binaries.
* Bit-vector operator `bvxnor` was previously mistakenly marked as
  left-assoicative in SMT-LIB. This has recently been corrected in SMT-LIB. We
  now restrict `bvxnor` to only allow two operands in order to avoid confusion
  about the semantics, since the behavior of n-ary operands to `bvxnor` is now
  undefined in SMT-LIB.
* SMT-LIB output for `get-model` command now conforms with the standard,
  and does *not* begin with the keyword `model`. The output
  is the same as before, only with this word removed from the beginning.
* Building with Python 2 is now deprecated.
* The SMT-LIB syntax for some extensions has been changed. Notably, set
  operators are now prefixed by `set.`, and relations by `rel.`. For example,
  `union` is now written `set.union`.
* Removed support for redundant logics `ALL_SUPPORTED` and `QF_ALL_SUPPORTED`,
  use `ALL` and `QF_ALL` instead.
