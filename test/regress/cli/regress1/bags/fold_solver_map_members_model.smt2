; COMMAND-LINE: --check-models
; REQUIRES: unrestricted-mode
; DISABLE-TESTER: model
; The model tester (--debug-check-models) fails here on cvc5 main too, on the
; values of applications of h2.
(set-logic HO_ALL)
(set-info :status sat)
; In a model, the value of each bag.map term must be the map of the value of
; its bag. The rules of bag.map restricted to members used to give q1 and q2
; one value, and check-models rejected the model.
(declare-const emp (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const bonus (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable Int))))
(declare-sort V 0)
(declare-fun h1 ((Nullable Int) (Nullable Int)) (Nullable V))
(declare-fun h2 ((Nullable Bool) (Nullable Int) (Nullable Int)) (Nullable V))
(define-fun padded () (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int)))
  (bag.map (lambda ((e (Tuple (Nullable Int) (Nullable Int))))
             (tuple ((_ tuple.select 0) e) ((_ tuple.select 1) e)
                    (as nullable.null (Nullable Int)) (as nullable.null (Nullable Int)) (as nullable.null (Nullable Int))))
           emp))
; SELECT e.*, h2(b.emp IS NULL, 0, b.emp) FROM (padded UNION ALL emp e, bonus b)
(define-fun q1 () (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable V)))
  (bag.map (lambda ((t (Tuple (Nullable Int) (Nullable Int) (Nullable Int))))
             (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t)
                    (h2 (nullable.some (nullable.is_null ((_ tuple.select 2) t))) (nullable.some 0) ((_ tuple.select 2) t))))
           ((_ table.project 0 1 2) (bag.union_disjoint padded (table.product emp bonus)))))
; SELECT e.*, h1(0, b.emp) FROM emp e LEFT JOIN bonus b ON FALSE
(define-fun q2 () (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable V)))
  (bag.map (lambda ((t (Tuple (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int))))
             (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t) (h1 (nullable.some 0) ((_ tuple.select 2) t))))
           (bag.union_disjoint
             (bag.filter (lambda ((t (Tuple (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int)))) false)
                         (table.product emp bonus))
             padded)))
(assert (distinct q1 q2))
(check-sat)
