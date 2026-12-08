; REQUIRES: unrestricted-mode
; Folds whose function ignores the order of the elements are accepted.
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const x Int)
(declare-const y Int)
(assert
 (or
  ; SUM
  (distinct (bag.fold (lambda ((e Int) (r Int)) (+ e r)) 0
                      (bag.union_disjoint (bag x 1) (bag y 1)))
            (+ x y))
  ; COUNT
  (distinct (bag.fold (lambda ((e Int) (r Int)) (+ r 1)) 0
                      (bag.union_disjoint (bag 7 1) (bag 5 2)))
            3)
  ; MIN
  (distinct (bag.fold (lambda ((e String) (r String)) (ite (str.< e r) e r))
                      "zzz" (bag.union_disjoint (bag "b" 1) (bag "a" 1)))
            "a")
  ; MAX
  (distinct (bag.fold (lambda ((e Int) (r Int)) (ite (> e r) e r)) 0
                      (bag.union_disjoint (bag 7 1) (bag 5 1)))
            7)
  ; the sum and count of AVG
  (distinct (bag.fold (lambda ((e Int) (r (Tuple Int Int)))
                        (tuple (+ e ((_ tuple.select 0) r))
                               (+ 1 ((_ tuple.select 1) r))))
                      (tuple 0 0) (bag.union_disjoint (bag 7 1) (bag 5 2)))
            (tuple 17 3))
  ; and
  (bag.fold (lambda ((e Bool) (r Bool)) (and e r)) true
            (bag.union_disjoint (bag true 1) (bag false 1)))
  ; MIN again, shown by the subsolver
  (distinct (bag.fold (lambda ((e Int) (r Int)) (- (+ e r) (ite (> e r) e r)))
                      100 (bag.union_disjoint (bag 7 1) (bag 5 1)))
            5)))
(check-sat)
