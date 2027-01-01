; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --model-cores=simple
; EXPECT-ERROR: (error "Fatal error in option parsing: cannot set option model-cores in safe mode, as this option does not support models")
; EXIT: 1
(set-logic QF_LIA)
(declare-const x Int)
(assert (> x 0))
(check-sat)
