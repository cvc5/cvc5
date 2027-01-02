; COMMAND-LINE: --cegqi-inf-int
; EXPECT: unsat
(set-logic LIRA)
(declare-const s Real)
(assert
  (forall ((x Int) (y Int))
    (=> (> (+ (* (/ 5.0 3.0) (to_real x)) (* 2.0 (to_real y))) s) (> y 0))))
(check-sat)
