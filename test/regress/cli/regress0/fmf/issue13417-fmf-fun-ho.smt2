; REQUIRES: unrestricted-mode
; DISABLE-TESTER: dump
; REQUIRES: no-competition
; COMMAND-LINE: --fmf-fun
; EXPECT: (error "Fatal error in option parsing: fmf-fun not supported in higher-order logic.")
; EXIT: 1
(set-logic HO_ALL)
(define-fun-rec p ((x Int)) Bool (ite (<= x 0) false (p (- x 1))))
(declare-fun g (Int) Bool)
(assert (= g p))
(assert (g 3))
(check-sat)
