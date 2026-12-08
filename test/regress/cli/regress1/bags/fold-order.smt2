; REQUIRES: unrestricted-mode
; bag.fold combines the elements in an unspecified order, and (- e r) gives
; different values in different orders. Both bags below are {1, 2}, so their
; folds are equal. They were rewritten in two different orders, -1 and 1.
(set-logic HO_ALL)
(set-info :status sat)
(define-fun f ((e Int) (r Int)) Int (- e r))
(declare-const x Int)
(declare-const y Int)
(assert (and (> x 1) (< x 3)))
(assert (and (> y 0) (< y 2)))
(assert (= (bag.fold f 0 (bag.union_disjoint (bag x 1) (bag y 1)))
           (bag.fold f 0 (bag.union_disjoint (bag 1 1) (bag 2 1)))))
(check-sat)
