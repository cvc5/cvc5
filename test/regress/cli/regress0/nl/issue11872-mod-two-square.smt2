; DISABLE-TESTER: alethe
; EXPECT: unsat
(set-logic QF_NIA)
(declare-const n Int)
(declare-const v Int)
(assert (= v (mod (* n (+ n 1)) 2)))
(assert (not (= 0 v)))
(check-sat)
