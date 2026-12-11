; REQUIRES: unrestricted-mode
; EXPECT: (error "Function terms are only supported with higher-order logic. Try adding the logic prefix HO_. Otherwise, the function argument of set.filter must be a lambda without free variables.")
; EXIT: 1
(set-logic QF_UFLIAFS)
(declare-fun p (Int) Bool)
(declare-const S (Set Int))
(declare-const x Int)
(assert (set.member x (set.filter p S)))
(check-sat)
