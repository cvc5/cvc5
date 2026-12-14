; REQUIRES: no-safe-mode
; COMMAND-LINE: --incremental --no-nl-cov
; EXPECT: unsat
; EXPECT: unsat
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(push 1)
(assert (and (= (* x x y) 1) (= (* x y y) y) (= (* x y) y) (not (= y 1))))
(check-sat)
(pop 1)
; the proof of this query should not use lemmas buffered in the previous one
(assert (and (< x 0) (not (= y 0)) (>= (* x y y) 0)))
(check-sat)
