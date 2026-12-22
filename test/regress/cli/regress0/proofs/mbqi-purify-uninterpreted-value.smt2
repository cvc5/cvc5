; COMMAND-LINE: --mbqi
; COMMAND-LINE: --mbqi-enum
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(assert (forall ((x U)) (P x)))
(assert (forall ((y U)) (not (P y))))
(check-sat)
