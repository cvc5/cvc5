; REQUIRES: unrestricted-mode
; set.fold combines the elements in an unspecified order, and (- e r) gives
; different values in different orders. Both sets below are {1, 2}, so their
; folds are equal. They were rewritten in two different orders.
(set-logic HO_ALL)
(set-info :status sat)
(define-fun f ((e Int) (r Int)) Int (- e r))
(declare-const T (Set Int))
(declare-const S (Set Int))
(assert (= S (set.singleton 2)))
(assert (= T (set.singleton 1)))
(assert (= (set.fold f 0 (set.union S T))
           (set.fold f 0 (set.union (set.singleton 1) (set.singleton 2)))))
(check-sat)
