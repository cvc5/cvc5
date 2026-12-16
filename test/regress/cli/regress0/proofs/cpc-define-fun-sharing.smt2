; EXPECT: unsat
; Ensures that the bodies of definitions in CPC proofs are printed with the
; global term sharing of the proof, where definitions are interleaved with the
; let terms they depend on and those that depend on them.
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-fun b () Bool)
(define-fun a1 () Int (+ (f 0) (f 0)))
(define-fun a2 () Int (+ (f a1) (f a1)))
(define-fun a3 () Int (+ (f a2) (f a2)))
(define-fun ax () Bool (and (> a3 0) (< a3 0) (or b (> (f 0) 0))))
(assert (or ax ax))
(assert (or (not b) ax))
(assert (or b ax))
(check-sat)
