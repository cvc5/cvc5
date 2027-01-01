; REQUIRES: no-safe-mode
; EXPECT: sat
; EXPECT: (error "cannot get value unless after a SAT or UNKNOWN response.")
; EXIT: 0
(set-option :produce-models true)
(set-option :incremental true)
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 0))
(check-sat)
(block-model :values)
(get-value (x))
