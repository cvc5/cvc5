; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((P 0)) (((mk (f U) (g U)))))
(assert (forall ((x U) (y U) (z U)) (or (= x y) (= y z) (= x z))))
(declare-const a P)
(declare-const b P)
(declare-const c P)
(declare-const d P)
(declare-const e P)
(assert (distinct a b c d e))
(check-sat)
