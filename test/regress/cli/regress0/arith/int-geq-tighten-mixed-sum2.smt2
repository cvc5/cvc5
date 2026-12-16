; Proof reconstruction of MACRO_ARITH_INT_GEQ_TIGHTEN where TO_REAL must be dropped from monomials to combine them.
; EXPECT: unsat
(set-logic QF_LIRA)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (>= (* 1.5 (to_real x)) (+ 0.5 (* 3.0 (to_real y)))))
(assert (< x (+ 1 (* 2 y))))
(check-sat)
