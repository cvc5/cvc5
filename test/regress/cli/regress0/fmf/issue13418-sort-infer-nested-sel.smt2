; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((P 0)) (((mk (f U) (g U)))))
(declare-const t P)
(assert (forall ((x U) (y U)) (= x y)))
(assert (not (= (f t) (g t))))
(check-sat)
