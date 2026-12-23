; Without incremental solving, get-qe is a query, since its query would
; otherwise remain asserted. Previously, the check-sat-assuming below was
; answered unsat.
; EXPECT: (not (>= a 9))
; EXPECT: (error "cannot make multiple queries unless incremental solving is enabled (try --incremental)")
; EXIT: 1
(set-logic LIA)
(declare-fun a () Int)
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
(check-sat-assuming ((< a 0)))
