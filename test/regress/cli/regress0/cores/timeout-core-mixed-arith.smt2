; EXPECT: unsat
; EXPECT: (
; EXPECT: n
; EXPECT: )
; Names of assertions that mix Int literals with Real terms must be kept in
; the timeout core.
(set-logic ALL)
(set-option :produce-unsat-cores true)
(declare-fun r () Real)
(assert (> r 0))
(assert (! (< r 0) :named n))
(get-timeout-core)
