; COMMAND-LINE: --incremental --check-proofs --proof-check=eager
; EXPECT: unsat
; EXPECT: unsat
(set-logic ALL)
(declare-fun P (Int) Bool)
(declare-const x Int)
(define-fun g ((y Int)) Bool (P y))
(define-fun k () Bool (and (<= x 0) (g 0)))
(assert k)
(assert (> x 1))
(check-sat)
(check-sat)
