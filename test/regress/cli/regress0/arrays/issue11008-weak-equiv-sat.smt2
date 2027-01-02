; COMMAND-LINE: --arrays-weak-equiv
; EXPECT: sat
(set-logic QF_ABV)
(declare-const a1 (Array (_ BitVec 1) (_ BitVec 1)))
(declare-const a2 (Array (_ BitVec 1) (_ BitVec 1)))
(declare-const i (_ BitVec 1))
(assert (= #b0 (select a2 #b0)))
(assert (= (store a2 #b0 #b1) (store (store a1 #b0 #b1) #b1 #b0)))
(check-sat)
