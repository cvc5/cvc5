; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((P 0)) (((mk (f U) (g U)))))
(declare-const a U)
(declare-const b U)
(assert (not (= a b)))
(assert (forall ((p P)) (= (f p) (g p))))
(check-sat)
