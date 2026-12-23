; REQUIRES: cocoa
; EXPECT: sat
; COMMAND-LINE: --ff-solver split
; COMMAND-LINE: --ff-solver gb
(set-logic QF_FF)
(define-sort F () (_ FiniteField 11))
(declare-const x F)
(declare-const y F)
(declare-const z F)
; x, y and z are bits
(assert (= (ff.mul x x) x))
(assert (= (ff.mul y y) y))
(assert (= (ff.mul z z) z))
(assert (= (ff.bitsum x y) (ff.bitsum x z)))
(check-sat)
