; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(assert (not (= (bag.fold (lambda ((x Int) (r Int)) (+ r 1)) 0 A) (bag.card A))))
(check-sat)
