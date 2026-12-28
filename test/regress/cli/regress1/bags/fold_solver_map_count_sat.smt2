; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-const A (Bag Int))
(declare-const B (Bag Int))
(assert (= (bag.count 5 (bag.map (lambda ((x Int)) (div x 2)) A)) 3))
(assert (= (bag.count 10 A) 1))
(check-sat)
