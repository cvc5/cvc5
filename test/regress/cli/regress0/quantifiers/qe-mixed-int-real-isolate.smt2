; EXPECT: (= r (+ s (to_real (ite b (to_int (+ r (* (- 1.0) s))) i))))
; The result must be false for b = true, r = 0.5 and s = 0. We previously
; returned (or b (= i (to_int (+ r (* (- 1.0) s))))), since the extended
; rewriter solved the equality for the ite term by rounding (- r s) to an
; integer.
(set-logic ALL)
(declare-const b Bool)
(declare-const i Int)
(declare-const r Real)
(declare-const s Real)
(get-qe (exists ((x Int))
  (and (> x 0) (= r (+ s (to_real (ite b (to_int (- r s)) i)))))))
