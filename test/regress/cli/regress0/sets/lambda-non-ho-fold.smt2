; REQUIRES: unrestricted-mode
; A closed lambda can be used in set.fold in a first-order logic.
(set-logic UFLIAFS)
(set-info :status unsat)
(declare-const S (Set Int))
(assert (= S (set.insert 1 2 (set.singleton 3))))
(assert (not (= (set.fold (lambda ((x Int) (y Int)) (+ x y)) 0 S) 6)))
(check-sat)
