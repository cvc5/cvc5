; REQUIRES: unrestricted-mode
; COMMAND-LINE: --arrays-exp
; EXPECT: unsat
(set-logic ALL)
(declare-datatypes ((Pair 2)) ((par (T S) ((pair (first T) (second S))))))
(define-sort PairIB () (Pair Int Bool))
(define-sort A () (Array Int (Pair Int PairIB)))
(assert (distinct
  ((as const A) (pair 2 (pair 1 false)))
  ((as const A) ((as pair (Pair Int PairIB)) 2 ((as pair PairIB) 1 false)))))
(check-sat)
