; REQUIRES: cocoa
; EXPECT: sat
; COMMAND-LINE: --ff-solver split
; COMMAND-LINE: --ff-solver gb
(set-logic QF_FF)
(define-sort F () (_ FiniteField 11))
(declare-const x F)
(declare-const y F)
(assert (not (= (ff.bitsum (as ff1 F) x) y)))
(check-sat)
