; Ethos does not support mixed integer and real arithmetic in reference files.
; DISABLE-TESTER: cpc-reference
; DISABLE-TESTER: alethe
; COMMAND-LINE: --check-proofs
; EXPECT: unsat
(set-logic ALL)
(define-fun i () Real (/ 0.0 0))
(assert (forall ((l Real)) (and false (= i 0))))
(check-sat)
