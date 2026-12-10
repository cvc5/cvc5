; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-fun f (Int) Int)
(declare-const A (Bag Int))
(assert (= (bag.count 5 (bag.map f A)) 2))
(check-sat)
