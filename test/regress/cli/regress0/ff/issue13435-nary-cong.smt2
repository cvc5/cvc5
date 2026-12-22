; REQUIRES: cocoa
; EXPECT: sat
(set-logic QF_FF)
(set-info :status sat)
(declare-const x (_ FiniteField 7))
(declare-const y (_ FiniteField 7))
(declare-const z (_ FiniteField 7))
(assert (= (ff.add x y) (ff.mul x y)))
(assert (not (= (ff.add x y z) (ff.mul x y z))))
(check-sat)
