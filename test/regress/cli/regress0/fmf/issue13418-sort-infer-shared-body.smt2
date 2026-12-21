; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun Q (U) Bool)
(declare-fun R (U U) Bool)
(declare-const c U)
(assert (forall ((x U)) (or (P x) (not (forall ((y U)) (R x y))))))
(assert (forall ((x U)) (or (Q x) (not (forall ((y U)) (R x y))))))
(assert (forall ((y U)) (R c y)))
(assert (forall ((x U)) (not (Q x))))
(check-sat)
