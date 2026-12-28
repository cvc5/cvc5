; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic ALL)
(declare-sort U 0)
(declare-const m (Array Bool U))
(assert (forall ((x U) (y U)) (= x y)))
(assert (not (= (select m true) (select m false))))
(check-sat)
