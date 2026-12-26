; The index of a tester is a name and not a term, hence it does not refer to
; the let-bound variable b.
; EXPECT: sat
(set-logic QF_DT)
(declare-datatype D ((a) (b)))
(assert (let ((b a)) (not ((_ is b) a))))
(check-sat)
