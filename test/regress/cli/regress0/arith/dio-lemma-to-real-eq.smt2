; EXPECT: unsat
; Diophantine conflict over an equality between to_real-wrapped integer terms.
(set-logic QF_NIRA)
(declare-fun u () Int)
(declare-fun k () Int)
(assert (= (* 2.0 (to_real u)) (* 7.0 (to_real k))))
(assert (>= u 1))
(assert (< u 2))
(check-sat)
