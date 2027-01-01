; COMMAND-LINE: --produce-proofs
; COMMAND-LINE: --produce-proofs --check-proofs
; DISABLE-TESTER: dump
; DISABLE-TESTER: unsat-core
; External proof checking is disabled because this test prints several
; proofs to the same output stream.
; DISABLE-TESTER: cpc
; DISABLE-TESTER: alethe
; REQUIRES: no-competition
; SCRUBBER: grep -o "unsat"
; EXPECT: unsat
; Building the full proof must not modify the proofs of theory lemmas, which
; share proof nodes with the SAT proof (this used to make the theory lemma
; proofs below depend on an input assertion that is not in their scope).
(set-logic QF_SLIA)
(declare-fun a () String)
(assert (= (str.++ a "0" (str.++ a a) "A") (str.++ "0" (str.from_code (str.len a)) (str.replace "A" (str.++ a "A") a))))
(check-sat)
(get-proof)
(get-proof :theory_lemmas)
