; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(assert (not (= (bag.card (bag.map (lambda ((x Int)) (div x 2)) A)) (bag.card A))))
(check-sat)
