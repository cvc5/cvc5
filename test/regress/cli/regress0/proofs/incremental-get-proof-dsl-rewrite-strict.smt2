; COMMAND-LINE: --incremental --produce-proofs --proof-granularity=dsl-rewrite-strict
; DISABLE-TESTER: dump
; DISABLE-TESTER: unsat-core
; External proof checking is disabled because this test prints several
; proofs to the same output stream.
; DISABLE-TESTER: cpc
; DISABLE-TESTER: alethe
; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; SCRUBBER: grep -o "unsat"
; EXPECT: unsat
; EXPECT: unsat
; Proofs of rewrites that are reused across check-sat calls must not have been
; modified by the post-processing of an earlier proof.
(set-logic SLIA)
(declare-fun x () String)
(push)
(assert (not (= (str.substr x 0 (* 2 (str.len x))) x)))
(check-sat)
(get-proof)
(pop)
(push)
(assert (not (= (str.substr x 0 (* 2 (str.len x))) x)))
(check-sat)
(get-proof)
(pop)
