; COMMAND-LINE: --no-bags-fold-solver
; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
; customers LEFT JOIN (SELECT customer, SUM(amount) FROM orders GROUP BY customer) ON true
; BagSolver::checkGroup used to get no part skolems for the table.group term
; of totals and crash.
(declare-const customers (Bag (Tuple Int Int)))
(declare-const orders (Bag (Tuple Int Int Int)))
(define-fun add ((o (Tuple Int Int)) (acc (Tuple Int Int))) (Tuple Int Int)
  (tuple ((_ tuple.select 0) o) (+ ((_ tuple.select 1) o) ((_ tuple.select 1) acc))))
(define-fun totals () (Bag (Tuple Int Int))
  ((_ table.aggr 0) add (tuple 0 0) ((_ table.project 0 1) orders)))
(define-fun pad ((c (Tuple Int Int))) (Tuple Int Int Int Int)
  (tuple ((_ tuple.select 0) c) ((_ tuple.select 1) c) 0 0))
(define-fun joined () (Bag (Tuple Int Int Int Int))
  (bag.union_disjoint
    (bag.map pad (bag.filter (lambda ((c (Tuple Int Int))) (= totals (as bag.empty (Bag (Tuple Int Int))))) customers))
    (table.product customers totals)))
(assert (distinct ((_ table.project 1 1) joined) (as bag.empty (Bag (Tuple Int Int)))))
(check-sat)
