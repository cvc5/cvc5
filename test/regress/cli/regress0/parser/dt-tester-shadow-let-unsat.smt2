; Ethos resolves the index of testers in the current scope in reference files.
; DISABLE-TESTER: cpc-reference
; EXPECT: unsat
(set-logic QF_DT)
(declare-datatype D ((a) (b)))
(assert (let ((b a)) ((_ is b) a)))
(check-sat)
