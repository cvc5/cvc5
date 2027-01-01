; REQUIRES: no-safe-mode
; COMMAND-LINE: --incremental --produce-models
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
; Each block below enumerates the implicants of a formula whose topmost symbol
; is a Boolean connective or a defined function, which must not be treated as a
; literal when blocking models.
(set-logic QF_UF)
(declare-const a Bool)
(declare-const b Bool)
(declare-const c Bool)
(define-fun f ((x Bool) (y Bool)) Bool (or x y))
(define-fun g ((x Bool) (y Bool)) Bool (=> x (not y)))

; an implication has two implicants, (not a) and b
(push)
(assert (=> a b))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

; a negated implication, whose implicants are (and a (not b)) and (and a (not c))
(push)
(assert (not (=> a (and b c))))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

; xor and distinct have two models over a and b
(push)
(assert (xor a b))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

(push)
(assert (distinct a b))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

(push)
(assert (not (distinct a b)))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

; applications of a defined function
(push)
(assert (f a b))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

(push)
(assert (g a b))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

; the same formulas below a disjunction
(push)
(assert (or c (=> a b)))
(assert (not c))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

(push)
(assert (or c (xor a b)))
(assert (not c))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

(push)
(assert (or c (distinct a b)))
(assert (not c))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

(push)
(assert (or c (f a b)))
(assert (not c))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)

; a defined function below an equality, whose implicants are (and c a), (and c b)
; and (and (not c) (not a) (not b))
(push)
(assert (= c (f a b)))
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(block-model :literals)
(check-sat)
(pop)
