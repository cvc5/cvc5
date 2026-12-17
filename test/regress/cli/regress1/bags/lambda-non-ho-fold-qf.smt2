; REQUIRES: unrestricted-mode
; Disable extended strings so that QF_ALL does not enable quantifiers.
; COMMAND-LINE: --no-strings-exp
; EXPECT: (error "Reducing bag.fold requires quantifiers in the background logic.")
; EXIT: 1
(set-logic QF_ALL)
(declare-const B (Bag Int))
(assert (= (bag.fold (lambda ((x Int) (y Int)) (+ x y)) 0 B) 5))
(check-sat)
