; COMMAND-LINE: --arrays-weak-equiv
; EXPECT: sat
(set-logic QF_ALIA)
(declare-const a1 (Array Int Int))
(declare-const i1 Int)
(declare-const i2 Int)
(declare-const v0 Int)
(assert (= (select a1 i1) v0))
(assert (= (store (store a1 1 1) i2 0) (store a1 1 v0)))
(assert (not (= v0 1)))
(check-sat)
