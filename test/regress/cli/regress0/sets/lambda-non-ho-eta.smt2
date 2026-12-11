; REQUIRES: unrestricted-mode
; The rewriter turns the lambda into the declared function p, which is not
; supported unless the logic is higher-order.
; EXPECT: (error "Function terms are only supported with higher-order logic. Try adding the logic prefix HO_.")
; EXIT: 1
(set-logic QF_UFLIAFS)
(declare-fun p (Int) Bool)
(declare-const S (Set Int))
(declare-const x Int)
(assert (set.member x (set.filter (lambda ((y Int)) (p y)) S)))
(check-sat)
