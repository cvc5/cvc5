; EXPECT: unsat
; (= x (some true)) and (= x ((as some (Option Bool)) true)) are equivalent, so
; the equality between them must not be rewritten as if the constants differed.
(set-logic QF_DT)
(declare-datatypes ((Option 1)) ((par (X) ((none) (some (val X))))))
(declare-const x (Option Bool))
(assert (not (= (= x (some true)) (= x ((as some (Option Bool)) true)))))
(check-sat)
