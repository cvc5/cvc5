; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int Int)))
(assert (not (= ((_ table.aggr 0) (lambda ((x (Tuple Int Int)) (y (Tuple Int Int))) (tuple ((_ tuple.select 0) x) (ite (< ((_ tuple.select 1) x) ((_ tuple.select 1) y)) ((_ tuple.select 1) x) ((_ tuple.select 1) y)))) (tuple 0 100) B) (bag.filter (lambda ((t (Tuple Int Int))) (> ((_ tuple.select 1) t) 0)) A))))
(assert (= (bag.map (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 0) t) 0)) (bag.filter (lambda ((t (Tuple Int Int))) (= ((_ tuple.select 0) t) 1)) B)) B))
(check-sat)
