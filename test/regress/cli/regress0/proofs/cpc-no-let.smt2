; REQUIRES: unrestricted-mode
; COMMAND-LINE: --no-proof-dag-global
; EXPECT: unsat
; Ensures we never print let in CPC proofs, even when global term sharing via
; define is disabled, since let is not permitted in Eunoia proofs.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun x () Int)
(define-fun g ((y Int)) Int (+ (f (+ y 1)) (f (+ y 1))))
(assert (forall ((z Int)) (! (> (f (+ (f z) (f z))) 0) :pattern ((f (+ (f z) (f z)))))))
(assert (< (g x) (+ (f (+ x 1)) (f (+ x 1)))))
(assert (= (f (+ (f 0) (f 0))) (- 1)))
(check-sat)
