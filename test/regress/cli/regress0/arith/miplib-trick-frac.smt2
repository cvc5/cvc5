; REQUIRES: unrestricted-mode
; COMMAND-LINE: --miplib-trick
; EXPECT: sat
(set-logic QF_LRA)
(declare-fun b () Bool)
(declare-fun y () Real)
(assert (=> b (= y 2.5)))
(assert (=> (not b) (= y 0.0)))
(assert (> y 1.0))
(check-sat)
