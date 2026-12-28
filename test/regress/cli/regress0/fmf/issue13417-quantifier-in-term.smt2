; REQUIRES: unrestricted-mode
; COMMAND-LINE: --fmf-fun
; EXPECT: unknown
(set-logic UFLIA)
(define-fun-rec p ((x Int)) Bool (ite (<= x 0) false (p (- x 1))))
(assert (= 1 (ite (exists ((y Int)) (and (<= 1 y) (<= y 1) (p y))) 1 0)))
(check-sat)
