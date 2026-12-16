; COMMAND-LINE: --proof-granularity=dsl-rewrite-strict
; EXPECT: unsat
(set-logic QF_LIA)
(declare-fun x () Int)
(assert (<= (* 3 x) 4))
(assert (> x 1))
(check-sat)
