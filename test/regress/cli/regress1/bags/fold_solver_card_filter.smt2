; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(assert (> (bag.card (bag.filter (lambda ((x Int)) (> x 2)) A)) (bag.card A)))
(check-sat)
