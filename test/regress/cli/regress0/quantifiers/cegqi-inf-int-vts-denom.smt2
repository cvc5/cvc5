; COMMAND-LINE: --cegqi-inf-int
; EXPECT: unsat
(set-logic LIRA)
(declare-const s Real)
(assert
  (forall ((x Int) (y Int))
    (= s (+ (* (/ 5.0 3.0) (to_real x)) (* 2.0 (to_real y))))))
(check-sat)
