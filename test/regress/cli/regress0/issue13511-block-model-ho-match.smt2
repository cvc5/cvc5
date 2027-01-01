; REQUIRES: unrestricted-mode
; COMMAND-LINE: --incremental --produce-models
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; As issue13511-block-model-connectives.smt2, for curried applications of
; defined functions and for match terms.
(set-logic HO_ALL)
(declare-datatypes ((L 0)) (((nil) (cons (hd Bool)))))
(declare-const a Bool)
(declare-const b Bool)
(declare-const l L)
(define-fun f ((x Bool) (y Bool)) Bool (or x y))

(push)
(assert (@ (f a) b))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

; the two implicants are ((_ is nil) l) and (and (not ((_ is nil) l)) (hd l))
(push)
(assert (match l ((nil true) ((cons h) h))))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)
