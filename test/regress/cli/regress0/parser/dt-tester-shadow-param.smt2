; The name of a tester's constructor may be shadowed by a parameter.
; EXPECT: sat
(set-logic ALL)
(declare-datatype L ((nil) (cons (hd Int) (tl L))))
(define-fun is-empty ((nil L)) Bool ((_ is nil) nil))
(declare-const x L)
(assert (is-empty x))
(check-sat)
