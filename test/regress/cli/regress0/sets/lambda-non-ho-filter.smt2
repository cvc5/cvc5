; REQUIRES: unrestricted-mode
; Lambdas without free variables are supported as the function arguments of
; set operators in logics that are not higher-order. Their bodies may contain
; free constants, here c.
(set-logic QF_UFLIAFS)
(set-info :status unsat)
(declare-const S (Set Int))
(declare-const x Int)
(declare-const c Int)
(assert (set.member x (set.filter (lambda ((y Int)) (> y c)) S)))
(assert (set.all (lambda ((y Int)) (< y 10)) S))
(assert (set.some (lambda ((y Int)) (>= y 10)) (set.insert c S)))
(assert (< c x))
(check-sat)
