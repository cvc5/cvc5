; COMMAND-LINE: --produce-proofs
; DISABLE-TESTER: dump
; DISABLE-TESTER: unsat-core
; External proof checking is disabled because this test prints several
; proofs to the same output stream.
; DISABLE-TESTER: cpc
; DISABLE-TESTER: alethe
; REQUIRES: no-competition
; SCRUBBER: grep -o "unsat"
; EXPECT: unsat
; Requesting the full proof again after the proofs of theory lemmas must
; terminate (this used to loop forever in the third request, because the
; earlier requests modified proof nodes that are shared between requests).
(set-logic ALL)
(declare-fun x () String)
(declare-fun y () String)
(assert (= (str.replace (str.replace x "B" (str.++ "B" "B")) "B" (str.++ y "B")) (str.++ y "B")))
(check-sat)
(get-proof)
(get-proof :theory_lemmas)
(get-proof)
