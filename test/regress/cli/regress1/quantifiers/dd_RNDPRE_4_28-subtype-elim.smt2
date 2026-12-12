; Ethos does not support mixed integer and real arithmetic in reference files.
; DISABLE-TESTER: cpc-reference
; EXPECT: unsat
(set-logic ALL)
(declare-const x1 Bool)
(assert (forall ((? Real)) (exists ((x Real)) (and x1 (< ? 0)))))
(check-sat)
