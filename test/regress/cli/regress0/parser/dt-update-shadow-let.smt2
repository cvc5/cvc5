; REQUIRES: unrestricted-mode
; The index of an updater is a name and not a term, hence it does not refer to
; the let-bound variable fst.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-datatype P ((mk (fst Int) (snd Int))))
(assert (let ((fst snd)) (= ((_ update fst) (mk 1 2) 5) (mk 1 5))))
(check-sat)
