; REQUIRES: unrestricted-mode
; The fold of {5, 7} with (- e r) is 2 in one order and -2 in the other. It
; was evaluated in the order the constants were created, here -2.
(set-logic HO_ALL)
(set-info :status sat)
(define-fun f ((e Int) (r Int)) Int (- e r))
(assert (= (bag.fold f 0 (bag.union_disjoint (bag 7 1) (bag 5 1))) 2))
(check-sat)
