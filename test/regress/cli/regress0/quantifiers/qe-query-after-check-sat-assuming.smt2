; Without incremental solving, get-qe is a query, since the assumption of a
; previous check-sat-assuming remains asserted. Previously, the get-qe below
; was answered true.
; EXPECT: sat
; EXPECT: (error "cannot make multiple queries unless incremental solving is enabled (try --incremental)")
; EXIT: 1
(set-logic LIA)
(declare-fun a () Int)
(check-sat-assuming ((< a 0)))
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
