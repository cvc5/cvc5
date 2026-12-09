; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-const B (Bag (Tuple Int Int)))
; B is the image of its own rows with key 1, with the second column set to 0
(assert (= B (bag.map (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 0) t) 0))
                      (bag.filter (lambda ((t (Tuple Int Int))) (= ((_ tuple.select 0) t) 1)) B))))
(assert (>= (bag.card B) 1))
(check-sat)
