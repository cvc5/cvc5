; REQUIRES: unrestricted-mode
; Lambdas without free variables are supported as the function arguments of
; bag operators in logics that are not higher-order.
(set-logic ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(declare-const x Int)
(assert (= A (bag.union_disjoint (bag 1 2) (bag 4 1))))
(assert (= (bag.count x (bag.map (lambda ((y Int)) (* 2 y)) A)) 2))
(assert (bag.member x (bag.filter (lambda ((y Int)) (> y 3)) A)))
(check-sat)
