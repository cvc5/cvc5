; REQUIRES: unrestricted-mode
; Two filters by lambdas that are syntactically different, and whose free
; constants a and b make them different predicates.
(set-logic QF_UFLIAFS)
(set-info :status sat)
(declare-const S (Set Int))
(declare-const a Int)
(declare-const b Int)
(assert (not (= (set.filter (lambda ((x Int)) (< x a)) S)
                (set.filter (lambda ((x Int)) (< x b)) S))))
(check-sat)
