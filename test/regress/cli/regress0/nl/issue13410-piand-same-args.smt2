; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(declare-const k Int)
(declare-const x Int)
(assert (< k 0))
(assert (= (piand k x x) 5))
(check-sat)
