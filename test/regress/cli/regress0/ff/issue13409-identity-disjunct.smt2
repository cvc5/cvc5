; REQUIRES: cocoa
; EXPECT: sat
(set-logic QF_FF)
(define-sort F () (_ FiniteField 5))
(declare-const x F)
; x = 1 or 2*(x+1) = 2*x+2; the second disjunct holds for every x
(assert (or (= x (as ff1 F))
            (= (ff.mul (as ff2 F) (ff.add x (as ff1 F)))
               (ff.add (ff.mul (as ff2 F) x) (as ff2 F)))))
(assert (= (ff.mul x x) (as ff4 F)))
(check-sat)
