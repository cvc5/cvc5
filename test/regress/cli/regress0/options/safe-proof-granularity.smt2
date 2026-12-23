; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --proof-granularity=dsl-rewrite-strict
; EXPECT-ERROR: (error "Fatal error in option parsing: expert option proof-granularity cannot be set in safe mode.")
; EXIT: 1
(set-logic QF_LIA)
(declare-const x Int)
(assert (<= (* 3 x) 4))
(assert (> x 1))
(check-sat)
