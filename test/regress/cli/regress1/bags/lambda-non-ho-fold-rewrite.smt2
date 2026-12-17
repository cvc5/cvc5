; REQUIRES: unrestricted-mode
; Disable extended strings so that QF_ALL does not enable quantifiers.
; COMMAND-LINE: --no-strings-exp
; The rewriter unrolls a fold over a bag with known multiplicity.
(set-logic QF_ALL)
(set-info :status unsat)
(declare-const x Int)
(assert (distinct (bag.fold (lambda ((a Int) (b Int)) (+ a b)) 0 (bag x 2)) (* 2 x)))
(check-sat)
