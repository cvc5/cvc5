; REQUIRES: unrestricted-mode
; The bound variable list of the lambda that f is expanded to belongs to the
; theory of quantifiers, which is not in the logic, and is not rewritten.
(set-logic HO_QF_UFLIA)
(set-info :status sat)
(define-fun f ((x Int)) Int (+ x 1))
(declare-fun g ((-> Int Int)) Int)
(assert (= (g f) 0))
(check-sat)
