; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-fun f (Int Int) Int)
(declare-const A (Bag Int))
(assert (= (bag.fold f 0 A) 7))
(assert (= (bag.card A) 2))
(check-sat)
