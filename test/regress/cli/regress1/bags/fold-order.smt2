; REQUIRES: unrestricted-mode
; SCRUBBER: grep -o "depends on the order of the elements"
; EXPECT: depends on the order of the elements
; EXIT: 1
; bag.fold combines the elements in an unspecified order, so its function
; must not depend on it, and (- e r) does. Both bags below are {1, 2}, but
; their folds used to be rewritten in two different orders, -1 and 1, and the
; answer was unsat.
(set-logic HO_ALL)
(define-fun f ((e Int) (r Int)) Int (- e r))
(declare-const x Int)
(declare-const y Int)
(assert (and (> x 1) (< x 3)))
(assert (and (> y 0) (< y 2)))
(assert (= (bag.fold f 0 (bag.union_disjoint (bag x 1) (bag y 1)))
           (bag.fold f 0 (bag.union_disjoint (bag 1 1) (bag 2 1)))))
(check-sat)
