; COMMAND-LINE: --check-models
; REQUIRES: unrestricted-mode
; The last call compares the value the model gives (bag.map swap B) with the
; map of the value of B. The model's value of the map is the value of its
; class: evaluating the map term instead agreed with B by construction, and a
; model in which (bag.map swap B) and (bag.filter diag B) differ was accepted.
(set-logic HO_ALL)
(set-info :status sat)
(declare-const B (Bag (Tuple Int Int)))
(declare-const R (Bag (Tuple Int Int)))
(declare-const e (Tuple Int Int))
(define-fun swap ((t (Tuple Int Int))) (Tuple Int Int) (tuple ((_ tuple.select 1) t) ((_ tuple.select 0) t)))
(define-fun diag ((t (Tuple Int Int))) Bool (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)))
(define-fun mx ((x (Tuple Int Int)) (r Int)) Int (ite (> ((_ tuple.select 1) x) r) ((_ tuple.select 1) x) r))
(define-fun first0 ((t (Tuple Int Int))) (Tuple Int Int) (tuple ((_ tuple.select 0) t) 0))
(define-fun phi ((X (Bag (Tuple Int Int)))) Bool
  (and (= (bag.map swap X) (bag.filter diag X))
       (not (= (bag.fold mx (- 100) (bag.setof X)) (bag.count (tuple 0 0) (bag.map first0 X))))))
(assert (phi B))
(assert (or (= B (as bag.empty (Bag (Tuple Int Int))))
            (and (= B (bag.union_disjoint R (bag e 1))) (not (phi R))
                 (= (bag.setof B) (bag.union_disjoint (bag.setof R) (bag e (ite (= (bag.count e R) 0) 1 0)))))))
(check-sat)
