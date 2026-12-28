; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic ALL)
(declare-sort U 0)
(assert (forall ((x U) (y U)) (= x y)))
(declare-const a1 (Array U Bool))
(declare-const a2 (Array U Bool))
(declare-const a3 (Array U Bool))
(assert (distinct a1 a2 a3))
(check-sat)
