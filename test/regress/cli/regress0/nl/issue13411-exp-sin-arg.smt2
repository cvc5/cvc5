; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(declare-const z Real)
(declare-const y Real)
(assert (= z 0.5))
(assert (=> (> z 0.0) (= y (- 1.0 (sin z)))))
(assert (>= (exp y) 2.0))
(check-sat)
