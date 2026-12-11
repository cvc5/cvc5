; Ethos does not support mixed integer and real arithmetic in reference files.
; DISABLE-TESTER: cpc-reference
; COMMAND-LINE: --enum-inst-interleave
; EXPECT: unsat
(set-logic ALL)
(assert (forall ((a Real)) (or (> 0 a) (> a 0.0))))
(check-sat)
