; REQUIRES: unrestricted-mode
; The rewriter eliminates a fold over a singleton without quantifiers.
(set-logic QF_UFLIAFS)
(set-info :status unsat)
(declare-const x Int)
(assert (distinct (set.fold (lambda ((a Int) (b Int)) (+ a b)) 0 (set.singleton x)) x))
(check-sat)
