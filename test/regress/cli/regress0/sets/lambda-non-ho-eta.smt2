; REQUIRES: unrestricted-mode
; The rewriter does not eliminate the lambda to the declared function p, which
; would require an equality between functions. Hence it is supported as the
; function argument of set.filter although the logic is not higher-order.
; EXPECT: unsat
(set-logic QF_UFLIAFS)
(declare-fun p (Int) Bool)
(declare-const S (Set Int))
(declare-const x Int)
(assert (set.member x (set.filter (lambda ((y Int)) (p y)) S)))
(assert (not (p x)))
(check-sat)
