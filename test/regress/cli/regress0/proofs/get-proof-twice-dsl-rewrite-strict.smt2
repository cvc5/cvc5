; COMMAND-LINE: --produce-proofs --proof-granularity=dsl-rewrite-strict
; COMMAND-LINE: --produce-proofs --check-proofs --dump-proofs --proof-granularity=dsl-rewrite-strict
; DISABLE-TESTER: dump
; DISABLE-TESTER: unsat-core
; External proof checking is disabled because the repeated get-proof
; commands print multiple proofs to the same output stream.
; DISABLE-TESTER: cpc
; DISABLE-TESTER: alethe
; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; SCRUBBER: grep -o "unsat"
; EXPECT: unsat
; Requesting the full proof more than once must not post-process proof nodes
; that the rewriter's proof generator caches and hands out again (this used to
; create a cyclic proof in the second request).
(set-logic SLIA)
(declare-fun x () String)
(assert (not (= (str.substr x 0 (* 2 (str.len x))) x)))
(check-sat)
(get-proof)
(get-proof)
