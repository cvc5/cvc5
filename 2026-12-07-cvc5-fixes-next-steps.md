# cvc5 fixes from the weekend checker report: next steps

Written 2026-12-07. Follows up `2026-12-07-weekend-checker-ratios.md`.
Nothing is committed. The changes are uncommitted on `master` in `~/cvc5-ajr`.

## Status

| issue | status |
|---|---|
| `aci_norm` on QF_BV/.../predicate_14352 | fixed, with a regression test |
| `mkScope` abort on QF_BV/log-slicing/bvmul_10–12 | fixed, no regression test yet |
| `_tuple_1` sort/constructor name clash (uhb_quantifiers) | left as a known limitation (decided) |

### Fix 1: `aci_norm` (`src/theory/bv/macro_rewrite_elaborator.cpp`)

- **Bug:** in `ensureProofForConcatMerge`, when an adjacent extract did not merge, the code did `curr[0] = currRew[0]`. That puts the *merged* term (e.g. `x[55:0]`) into the grouped concat, where the original extracts belong. The `ACI_NORM` step that follows is then false.
- **Fix:** `curr[0] = curr[0][0];`.
- **Why `--check-proofs` passes anyway:** this elaboration only runs at the DSL granularity used when printing Eunoia proofs.
- **Test:** `test/regress/cli/regress0/bv/concat-extract-merge-elab.smt2`, added to `test/regress/cli/CMakeLists.txt`. It fails without the fix and passes with it.
- **Checked:** ethos 10a4a049 checks predicate_14352 as `correct`. All regress0/bv tests pass except `test00.smtv1.smt2`, which also fails in the base tester (a parse error, unrelated).

### Fix 2: `mkScope` abort (`src/smt/proof_post_processor.cpp`)

- **Not a regression:** a 2026-11-18 build fails the same way. The 12-01 run was probably just the first to include the BV benchmarks.
- **Cause:**
  - Non-clausal simplification (`TrustSubstitutionMap::getProofFor`) adds `MACRO_SR_EQ_INTRO` with `useExpected=true`, so the step's conclusion `n = d_subs.apply(n, rw)` is never checked.
  - The post-processor then expands the step by substituting first and rewriting afterwards.
  - The BV rewriter is not confluent, so that gives a different normal form: a `bvor` with its children ordered differently, plus a `concat(bvand …, #b0…)` that the other form has absorbed.
  - The expansion therefore proved `t = tr` with `tr != res[1]`. `res` was left as an `ASSUME`, which broke the final scope.
- **Fix:** in the `MACRO_SR_EQ_INTRO` expansion, if `res` is given, `res[0] == t` and `res[1] != tr`, add a trusted `tr = res[1]` step (`TrustId::SUBS_MAP`) and connect it with TRANS.
- **Checked:**
  - bvmul_10 gives a proof in 163 s, and ethos checks it as `correct`. It contains no trust steps, because RARE/DSL filled in the bridge step.
  - bvmul_11 and bvmul_12 finish with `unsat` and no abort (278 s and 367 s).

## To do

1. **Check the bvmul_11 and bvmul_12 proofs with ethos.** Those runs were stopped for low memory. The proofs are in `~/ai-dev/tmp/claude/ck/bv11.cpc` and `bv12.cpc`, if that directory still exists; otherwise regenerate them. Run ethos on them one at a time, because memory is tight.
2. **Finish the regress0 run with proofs.** It got through 2,940 of the tests before it was stopped for memory.
   - 3 of the failures passed when rerun.
   - 9 fail in the **base** tester, so they are unrelated: `bv/test00`, the `tptp/*` tests, `arith/issue7984-quant-trans`, `issue10813-set-logic` and `datatypes/repeated-selectors-2769`.
   - Rerun the rest at lower parallelism: `run_regression.py --ethos-binary <ethos> --cpc-sig-dir proofs/eo build/dbg/bin/cvc5 <test>`.
   - Also run regress1 BV and proof tests if time allows.
3. **Find a regression test for fix 2.** Two options:
   - **ddSMT on bvmul_10.** Temporarily print to `std::cerr` at the mismatch point in the post-processor and use that line as the oracle, so each run can stop early. Use low parallelism. A check takes up to about 2 minutes at first.
   - **A hand-built case.** A variable substituted by a rewritten `bvor`/`concat` term, used inside a larger `bvor`/`concat`, so that rewriting with rewritten ranges and rewriting after substitution disagree.
4. **Optional, root cause of fix 2:** the BV rewriter's non-confluence on `bvor` over `concat` (the concat pull-up rewrites). Fix 2 works around it rather than fixing it.
5. **Commit and open PRs.** Use one PR per fix, since they are independent; each touches one source file. Mention the weekend report's benchmarks in each PR description.
6. **Update the checker report.** Rerun the three affected benchmarks with the fixed cvc5, then remove bvmul_10–12 and predicate_14352 from the "cvc5 problems" list in `2026-12-07-weekend-checker-ratios.md`.

## Notes

- Name hand-made proof files `*.cpc`, not `*.eo`. ethos parses `.eo` as a signature and rejects `let`.
- `build/safe-ci` rejects `--safe-mode=safe` and expert options; use `build/dbg` for those.
- There is a scratch ethos worktree at `~/ai-dev/tmp/claude/ethos-10a4` (10a4a049, the weekend's ethos). Remove it with `git -C ~/ethos worktree remove --force ~/ai-dev/tmp/claude/ethos-10a4`.
- `build/safe-ci` and `build/dbg` both contain the two fixes.
