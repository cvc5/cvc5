; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun Q (U) Bool)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(assert (forall ((x U)) (= (P x) (forall ((y U)) (= y x)))))
(assert (forall ((x U)) (= (Q x) (forall ((y U)) (= y x)))))
(assert (Q b))
(assert (distinct a c))
(check-sat)
