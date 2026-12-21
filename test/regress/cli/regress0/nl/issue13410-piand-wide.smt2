; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-const x Int)
(assert (= (piand 4294967299 8 12) 8))
(assert (= x 8))
(assert (= (piand 4294967299 x 12) 8))
(check-sat)
