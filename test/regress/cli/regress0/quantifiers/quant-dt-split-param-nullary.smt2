; EXPECT: unsat
(set-logic ALL)
(declare-datatype Option (par (A) ((none) (some (value A)))))
(declare-fun p (Int) Bool)
(assert (forall ((d (Option Int))) (=> ((_ is some) d) (p (value d)))))
(assert (not (p 3)))
(check-sat)
