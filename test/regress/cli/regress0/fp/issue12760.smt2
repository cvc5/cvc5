; REQUIRES: unrestricted-mode
; COMMAND-LINE: --fp-exp
; EXPECT: sat
(set-logic QF_BVFP)
(declare-const a2 (_ FloatingPoint 2 2))
(assert (= a2 (_ +zero 2 2)))
(declare-const a3 (_ FloatingPoint 2 3))
(assert (= a3 (_ +zero 2 3)))
(declare-const a4 (_ FloatingPoint 2 4))
(assert (= a4 (_ +zero 2 4)))
(declare-const a5 (_ FloatingPoint 2 5))
(assert (= a5 (_ +zero 2 5)))
(declare-const a6 (_ FloatingPoint 2 6))
(assert (= a6 (_ +zero 2 6)))
(declare-const a7 (_ FloatingPoint 2 7))
(assert (= a7 (_ +zero 2 7)))
(declare-const a8 (_ FloatingPoint 2 8))
(assert (= a8 (_ +zero 2 8)))
(check-sat)
