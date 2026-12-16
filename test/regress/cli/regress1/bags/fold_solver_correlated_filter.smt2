; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; the rows of A with a match in T and the rows with no match make up A
(declare-const A (Bag (Tuple Int Int)))
(declare-const T (Bag (Tuple Int)))
(define-fun no_match ((u (Tuple Int Int))) Bool
  (= (bag.filter (lambda ((v (Tuple Int))) (= ((_ tuple.select 0) u) ((_ tuple.select 0) v))) T)
     (as bag.empty (Bag (Tuple Int)))))
(assert (not (= (bag.card A)
                (+ (bag.card (bag.filter (lambda ((u (Tuple Int Int))) (no_match u)) A))
                   (bag.card (bag.filter (lambda ((u (Tuple Int Int))) (not (no_match u))) A))))))
(check-sat)
