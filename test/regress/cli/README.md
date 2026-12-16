# Regression

## Regression Levels

cvc5's regression tests are divided into 5 levels (level 0 to 4), based on
their run time (`production` build with `--assertions`).
Higher regression levels are reserved for longer running regressions.

The time limits for each level are:

* **Level 0:** <= 1s
* **Level 1:** <= 5s
* **Level 2:** <= 10s
* **Level 3:** <= 100s
* **Level 4:** > 100s

## Running Regression Tests

For running regressions tests, see the
[INSTALL](https://github.com/cvc5/cvc5/blob/main/INSTALL.rst#testing-cvc5)
file.

By default, each invocation of cvc5 is done with a 10 minute timeout. To use a
different timeout, set the `TEST_TIMEOUT` environment variable:

```
TEST_TIMEOUT=0.5 ctest -L regress0
```

This runs regression tests from level 0 with a 0.5 second timeout.

In order to run regressions with an option turned on, set the
`CVC5_REGRESSION_ARGS` environment variable:

```
CVC5_REGRESSION_ARGS="--ackermann" ctest -L regress0
```

This runs regression tests from level 0 with the `--ackermann` option.

The `cpc` tester uses Ethos reference checking for non-incremental benchmarks
in safe builds. Stable and unrestricted builds use ordinary Ethos proof checking.
Benchmarks that enable incremental solving with `--incremental`,
`-i` (including bundles such as `-iq`), or `(set-option :incremental true)`,
or use `push`/`pop`, use ordinary proof checking instead. Ethos still checks their
complete proofs in safe builds, but does not check their assumptions against the
original input's scopes. Benchmarks that use `reset` also use ordinary proof
checking, since `reset` in a reference file also clears the CPC signature.

Ethos reads the numerals of a benchmark as reals only if its logic is restricted
to real arithmetic (e.g. `QF_LRA` or `NRA`). In other logics, e.g. `ALL`, it reads
them as integers. Unlike cvc5, Ethos then rejects benchmarks that apply integer
numerals to real terms, e.g. `(> x 1)` for a real `x`, even if they use no integer
terms otherwise. Such benchmarks need `DISABLE-TESTER: cpc-reference` (see below).

To disable reference checking for a whole run, pass `--tester-exc cpc-reference`
to `run_regression.py`, e.g. with:

```
RUN_REGRESSION_ARGS="--tester-exc cpc-reference" ctest -L regress0
```

## Adding New Regressions

To add a new regression file, add the file to git, for example:

```
git add regress/regress0/testMyFunctionality.cvc
```

Also add it to [CMakeLists.txt](CMakeLists.txt) in this directory.

A number of regressions exist under test/regress that are not listed in
[CMakeLists.txt](CMakeLists.txt). These are regressions that may someday be
included in the standard suite of tests, but are not yet included (perhaps they
test functionality not yet supported).

The following types of regression files are supported:

- `*.smt`: An [SMT1.x](http://smtlib.cs.uiowa.edu/papers/format-v1.2-r06.08.30.pdf) benchmark
- `*.smt2`: An [SMT 2.x](http://smtlib.cs.uiowa.edu/papers/smt-lib-reference-v2.6-r2017-07-18.pdf) benchmark
- `*.sy`: A [SyGuS](http://sygus.seas.upenn.edu/files/SyGuS-IF.pdf) benchmark
- `*.p`: A [TPTP](http://www.cs.miami.edu/~tptp/TPTP/SyntaxBNF.html) benchmark

## Directives

In the regression file, you can specify expected stdout, stderr, and exit codes
with the following directives:

```
% EXPECT: stdout
% EXPECT-ERROR: stderr
% EXIT: 0
```

This example expects an exit status of 0 from cvc5, the single line "stderr" on
stderr, and the single line "stdout" on stdout. You can repeat `EXPECT` and
`EXPECT-ERROR` lines as many times as you like, and at different points of the
file.  This is useful for multiple queries:

```
% EXPECT: INVALID
QUERY FALSE;
% EXPECT: VALID
QUERY TRUE;
% EXPECT-ERROR: cvc5 Error:
% EXPECT-ERROR: Parse Error: regress.cvc:7.13: Unexpected token: 'error'.
syntax error;
% EXIT: 1
```

Note that the directives are in comments, so if the benchmark file is an smt2
file for example, the first character would be `;` instead of `%`.

Benchmark files can also specify the command line options to be used when
executing cvc5, for example:

```
% COMMAND-LINE: --incremental
```

If multiple `COMMAND-LINE` directives are used, the regression is run with each
set of options separately.

Do not use `--safe-mode` or `--check-proofs` in `COMMAND-LINE` directives. The
safe mode of a regression run is determined by the build configuration (see
`REQUIRES: unrestricted-mode` below), and proof checking is done by the proof
testers (e.g. the `proof` tester passes `--check-proofs`, which in safe builds
also checks that proofs are complete).

Sometimes, the expected output or error output may need some processing. This
is done with the `SCRUBBER` and `ERROR-SCRUBBER` directives. The command
specified by the `SCRUBBER`/`ERROR-SCRUBBER` directive is applied to the output
before the the output is matched against the `EXPECT`/`EXPECT-ERROR` directives
respectively. For example:

```
; SCRUBBER: sed -e 's/The fact in question: .*$/The fact in question: TERM/' -e 's/in a linear logic: .*$/in a linear logic: TERM/'
; EXPECT: (error "A non-linear fact was asserted to arithmetic in a linear logic.
; EXPECT: The fact in question: TERM
; EXPECT: ")
```

The `SCRUBBER` directive in this example replaces the actual term by a fixed
string `TERM` to make the regression test robust to the actual term printed
(e.g. there could be multiple non-linear facts and it is ok if any of them is
printed).

Sometimes, certain benchmarks only apply to certain cvc5
configurations. The `REQUIRES` directive can be used to only run
a given benchmark when a feature is supported. For example:

```
; REQUIRES: cryptominisat
```

This benchmark is only run when CryptoMiniSat has been configured.  Multiple
`REQUIRES` directives are supported. For a list of features that can be listed
as a requirement, refer to cvc5's `--show-config` output. Features can also be
excluded by adding the `no-` prefix, e.g. `no-cryptominisat` means that the
test is not valid for builds that include CryptoMiniSat support.

Two features are of special note. Builds configured with `./configure.sh safe` or
`./configure.sh stable` restrict the options and the logics that cvc5 accepts.
The regression runner does *not* infer these restrictions from cvc5's output,
so a benchmark that such a build rejects must say so explicitly. Apart from the
`safe-mode` and `stable-mode` features reported by `--show-config`, the
regression runner synthesizes the feature `unrestricted-mode`, which is
supported exactly when neither of the former two is. Thus, use:

```
; REQUIRES: unrestricted-mode
```

if the benchmark is admissible in neither safe nor stable mode, e.g. it uses
`declare-pool`, sets an expert option, sets more than one regular option, or
uses a logic that both modes restrict, and:

```
; REQUIRES: no-safe-mode
```

if it is admissible in stable mode but not in safe mode, e.g. it uses
`define-fun-rec` or `define-funs-rec`, or sets a regular option that does not
support proofs. Recursive-definition tests that also require expert options or
other features unavailable in stable mode still need `unrestricted-mode`.

Note that `REQUIRES` applies to the entire file, i.e. it is evaluated before the
individual `COMMAND-LINE` configurations are considered. Annotating a benchmark
thus disables all of its configurations, so it should be annotated based on the
strictest requirement of any of its configurations.

To disable a specific type of test, the `DISABLE-TESTER` directive can be used.
The following example disables the abduct tester for a regression:

```
; DISABLE-TESTER: abduct
```

Multiple testers can be disabled using multiple `DISABLE-TESTER` directives. In
general, each `DISABLE-TESTER` directive disables only the specified tester. The
exceptions are the `proof` and `cpc` testers. Disabling `proof`, which directs
cvc5 to check generated proofs internally, also disables testers that check the
printed versions of those proofs (e.g., `cpc` and `cpc-kairos`). Disabling
`cpc` also disables `cpc-kairos`, since both check the CPC proof format.
Disabling `cpc-kairos` alone leaves `cpc` enabled.

The directive additionally accepts `cpc-reference`, which is not a tester itself:

```
; DISABLE-TESTER: cpc-reference
```

This disables only the reference checking that the `cpc` tester does in safe
builds. Ethos still checks the proof, but not that its assumptions are assertions
of the benchmark. Use it for benchmarks with valid proofs whose input Ethos cannot
parse as a reference file or that it interprets differently from cvc5, e.g. because
they use a name introduced by `:named`, mix integer and real arithmetic, or apply
`and` or `or` to a single argument.
Other testers, including `cpc-kairos`, are not affected.
