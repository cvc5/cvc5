; REQUIRES: unrestricted-mode
; SCRUBBER: grep -o "depends on the order of the elements"
; EXPECT: depends on the order of the elements
; EXIT: 1
; table.aggr folds each group in an unspecified order. The function keeps
; column 1 of the last element, which differs within the group of column 0.
(set-logic HO_ALL)
(define-fun f ((t (Tuple Int Int)) (r (Tuple Int))) (Tuple Int)
  (tuple ((_ tuple.select 1) t)))
(declare-const A (Table Int Int))
(assert (= ((_ table.aggr 0) f (tuple 0) A) (bag (tuple 1) 1)))
(check-sat)
