; REQUIRES: unrestricted-mode
; EXPECT: (error "Term of kind set.fold requires quantifiers in the background logic.")
; EXIT: 1
(set-logic QF_UFLIAFS)
(declare-const S (Set Int))
(assert (= (set.fold (lambda ((x Int) (y Int)) (+ x y)) 0 S) 5))
(check-sat)
