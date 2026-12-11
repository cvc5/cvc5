; REQUIRES: unrestricted-mode
; EXPECT: (error "Function terms are only supported with higher-order logic. Try adding the logic prefix HO_. Otherwise, the function argument of set.filter must be a lambda without free variables.")
; EXIT: 1
(set-logic UFLIAFS)
(declare-const S (Set Int))
(assert (forall ((y Int)) (set.member y (set.filter (lambda ((x Int)) (> x y)) S))))
(check-sat)
