; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference
; EXPECT: unsat
(set-logic UFBV)
(declare-sort U 0)
(declare-fun f ((_ BitVec 2)) U)
(declare-const x0 (_ BitVec 2))
(declare-const x1 (_ BitVec 2))
(declare-const x2 (_ BitVec 2))
(declare-const x3 (_ BitVec 2))
(declare-const x4 (_ BitVec 2))
(assert (distinct (f x0) (f x1) (f x2) (f x3) (f x4)))
(assert (forall ((y U)) (= y y)))
(check-sat)
