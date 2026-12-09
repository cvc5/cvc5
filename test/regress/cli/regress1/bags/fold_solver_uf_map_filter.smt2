; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-fun f (Int) Int)
(declare-fun p (Int) Bool)
(declare-const A (Bag Int))
; the image of a filter is included in the image
(assert (> (bag.count 7 (bag.map f (bag.filter p A))) (bag.count 7 (bag.map f A))))
(check-sat)
