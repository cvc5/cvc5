; REQUIRES: unrestricted-mode
; EXPECT: unsat
; Over two elements, the closure is R union R.R.
(set-logic ALL)
(declare-fun R () (Relation (_ BitVec 1) (_ BitVec 1)))
(assert (not (= (rel.tclosure R) (set.union R (rel.join R R)))))
(check-sat)
