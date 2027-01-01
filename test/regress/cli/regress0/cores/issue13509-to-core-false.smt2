; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: unsat
; EXPECT: (
; EXPECT: a
; EXPECT: c
; EXPECT: )
; The assertion c is preprocessed to false, which makes b irrelevant.
(set-logic QF_LIA)
(set-option :produce-unsat-cores true)
(declare-const x Int)
(declare-const y Int)
(assert (! (= x 5) :named a))
(assert (! (> y 0) :named b))
(check-sat)
(assert (! (< x 3) :named c))
(get-timeout-core)
