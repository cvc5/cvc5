; REQUIRES: unrestricted-mode
; COMMAND-LINE: --fmf-fun
; EXPECT: unknown
(set-logic HO_ALL)
(define-fun-rec p ((x Int)) Bool (ite (<= x 0) false (p (- x 1))))
(declare-fun g (Int) Bool)
(assert (= g p))
(assert (g 3))
(check-sat)
