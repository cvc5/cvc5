; REQUIRES: unrestricted-mode
; EXPECT: unsat
; Ensures that function definitions (as lambdas) are printed after the
; definitions of the constants they depend on in CPC proofs.
(set-logic HO_ALL)
(declare-fun f (Int) Int)
(define-fun c () Int (f 0))
(define-fun g ((x Int)) Int (+ x c))
(assert (> (g 1) (+ (g 1) 1)))
(check-sat)
