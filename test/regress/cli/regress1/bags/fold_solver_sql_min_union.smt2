; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; SQL MIN(c) ignores NULLs: the min over A union all B is the min of the two mins
(declare-const A (Bag (Tuple (Nullable Int))))
(declare-const B (Bag (Tuple (Nullable Int))))
(define-fun least ((a (Nullable Int)) (b (Nullable Int))) (Nullable Int)
  (ite (nullable.is_null a) b (ite (nullable.is_null b) a (ite (< (nullable.val a) (nullable.val b)) a b))))
(define-fun min ((x (Tuple (Nullable Int))) (y (Nullable Int))) (Nullable Int) (least ((_ tuple.select 0) x) y))
(assert (not (= (bag.fold min (as nullable.null (Nullable Int)) (bag.union_disjoint A B))
                (least (bag.fold min (as nullable.null (Nullable Int)) A) (bag.fold min (as nullable.null (Nullable Int)) B)))))
(check-sat)
