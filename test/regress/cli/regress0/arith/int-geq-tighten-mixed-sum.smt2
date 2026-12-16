; Proof reconstruction of MACRO_ARITH_INT_GEQ_TIGHTEN where TO_REAL must be dropped from monomials to combine them.
; EXPECT: unsat
(set-logic QF_LIRA)
(declare-fun x () Int)
(assert (<= (- 0.5 (to_real x)) (* 0.5 (to_real x))))
(assert (< x 1))
(check-sat)
