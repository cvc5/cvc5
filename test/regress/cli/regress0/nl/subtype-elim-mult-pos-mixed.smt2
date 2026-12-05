; EXPECT: unsat
; Subtype elimination for ARITH_MULT_POS with a product of integer terms.
(set-logic ALL)
(declare-const u Int)
(declare-const r Real)
(assert (<= 0 u))
(assert (or (= r 2.0) (= r 0.0)))
(assert (= (* u (to_int r)) 7))
(check-sat)
