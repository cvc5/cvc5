; COMMAND-LINE: --proof-granularity=dsl-rewrite-strict
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(assert (not (= (str.contains x (str.replace x "A" x)) (= x (str.replace x "A" x)))))
(check-sat)
