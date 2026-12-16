; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; SQL COUNT(*) over A union all B, written as a fold that starts from the count of A
(declare-const A (Bag Int))
(declare-const B (Bag Int))
(define-fun cnt ((x Int) (y (Nullable Int))) (Nullable Int) (nullable.some (+ (nullable.val y) 1)))
(assert (not (= (bag.fold cnt (bag.fold cnt (nullable.some 0) A) B)
                (nullable.some (+ (bag.card A) (bag.card B))))))
(check-sat)
