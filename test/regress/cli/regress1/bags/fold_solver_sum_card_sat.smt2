; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-const A (Bag Int))
(define-fun sum ((x Int) (r Int)) Int (+ x r))
(assert (= (bag.fold sum 0 A) 10))
(assert (= (bag.card A) 3))
(check-sat)
