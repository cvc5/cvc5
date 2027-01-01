; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: sat
; EXPECT: unsat
(set-logic ALL)
; the declared sort is used, not the builtin sort with the same name
(push 1)
(declare-sort Set 1)
(declare-const a (Set Bool))
(declare-const b (Set Bool))
(declare-const c (Set Bool))
(declare-const d (Set Bool))
(declare-const e (Set Bool))
(assert (distinct a b c d e))
(check-sat)
(pop 1)
(push 1)
(define-sort Set (X) (Array Int X))
(declare-const a (Set Bool))
(assert (select a 0))
(check-sat)
(pop 1)
; the builtin sort is used again after the pop
(declare-const a (Set Bool))
(declare-const b (Set Bool))
(declare-const c (Set Bool))
(declare-const d (Set Bool))
(declare-const e (Set Bool))
(assert (distinct a b c d e))
(check-sat)
