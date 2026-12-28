; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(declare-const a Int)
(assert (bag.member a A))
(assert (< (bag.fold (lambda ((x Int) (r Int)) (ite (> x r) x r)) a A)
           (bag.fold (lambda ((x Int) (r Int)) (ite (< x r) x r)) a A)))
(check-sat)
