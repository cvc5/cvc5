; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-const B (Bag Int))
; B is the image of its own non-negative elements under halving
(assert (= B (bag.map (lambda ((x Int)) (div x 2)) (bag.filter (lambda ((x Int)) (>= x 0)) B))))
(assert (= (bag.card B) 2))
(check-sat)
