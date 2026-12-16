; COMMAND-LINE: --proof-granularity=dsl-rewrite-strict
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(assert (= (str.++ "c" x) (str.++ x "a")))
(check-sat)
