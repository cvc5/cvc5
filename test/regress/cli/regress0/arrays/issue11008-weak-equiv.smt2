; COMMAND-LINE: --arrays-weak-equiv
; EXPECT: unsat
(set-logic QF_ABV)
(declare-const a1 (Array (_ BitVec 1) (_ BitVec 1)))
(declare-const a2 (Array (_ BitVec 1) (_ BitVec 1)))
(declare-const i (_ BitVec 1))
(assert (= #b0 (select a2 #b0)))
(assert (= #b1 (select a2 i)))
(assert (= (store a2 #b0 #b1) (store (store a1 #b0 #b1) #b1 #b0)))
(assert (not (= a2 (store a2 #b0 #b1))))
(check-sat)
