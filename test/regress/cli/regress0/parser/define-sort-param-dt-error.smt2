; DISABLE-TESTER: dump
; REQUIRES: no-competition
; SCRUBBER: grep -o "Subexpressions must have the same type"
; EXPECT: Subexpressions must have the same type
; EXIT: 1
(set-logic ALL)
(declare-datatype Pair (par (X Y) ((pair (fst X) (snd Y)))))
(define-sort Swap (X Y) (Pair Y X))
(declare-const q (Swap Int Bool))
(assert (= q (pair 2 false)))
(check-sat)
