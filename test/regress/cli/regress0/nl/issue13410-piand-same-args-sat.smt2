; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-const k Int)
(declare-const x Int)
(assert (< k 0))
(assert (= (mod x 0) 7))
(assert (= (piand k x x) 0))
(check-sat)
