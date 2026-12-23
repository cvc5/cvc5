; REQUIRES: poly
; EXPECT: sat
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
; x^16 < 1000000
(assert (< (* x x x x x x x x x x x x x x x x) 1000000.0))
; (y^2+1) (y^2+2) (y-x-3) > 0
(assert (> (* (+ (* y y) 1.0) (+ (* y y) 2.0) (- y x 3.0)) 0.0))
; (y^2+1) (y^2+3) (y^2+2)^3 (y+x)^3 < 0
(assert (< (* (+ (* y y) 1.0) (+ (* y y) 3.0) (+ (* y y) 2.0) (+ (* y y) 2.0) (+ (* y y) 2.0) (+ y x) (+ y x) (+ y x)) 0.0))
(assert (= (* z z z z z) (+ z 3.0)))
(check-sat)
