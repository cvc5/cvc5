; COMMAND-LINE: --mbqi
; EXPECT: unsat
; The first quantified formula is false for y = 0 and w = 1, since (p 0.0) is
; false by the second one. We previously answered sat, since the extended
; rewriter solved the equality for the ite term by rounding (- y 0.5) to an
; integer, which made the MBQI query false.
(set-logic ALL)
(declare-fun p (Real) Bool)
(assert (forall ((y Real) (w Int))
  (or (p y) (<= w 0)
      (= y (+ 0.5 (to_real (ite (> w 0) (to_int (- y 0.5)) w)))))))
(assert (forall ((y Real)) (=> (p y) (> y 1.0))))
(check-sat)
