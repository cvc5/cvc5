; REQUIRES: unrestricted-mode
; SCRUBBER: grep -o "depends on the order of the elements"
; EXPECT: depends on the order of the elements
; EXIT: 1
; set.fold combines the elements in an unspecified order, so its function
; must not depend on it, and (- e r) does. Both sets below are {1, 2}, but
; their folds used to be rewritten in two different orders.
(set-logic HO_ALL)
(define-fun f ((e Int) (r Int)) Int (- e r))
(declare-const T (Set Int))
(declare-const S (Set Int))
(assert (= S (set.singleton 2)))
(assert (= T (set.singleton 1)))
(assert (= (set.fold f 0 (set.union S T))
           (set.fold f 0 (set.union (set.singleton 1) (set.singleton 2)))))
(check-sat)
