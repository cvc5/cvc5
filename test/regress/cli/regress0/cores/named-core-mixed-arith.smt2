; COMMAND-LINE: --incremental
; EXPECT: unsat
; EXPECT: (
; EXPECT: n
; EXPECT: )
; EXPECT: unsat
; EXPECT: (
; EXPECT: m
; EXPECT: )
; Names of assertions that mix Int literals with Real terms must be kept in
; the unsat core, also after the assertion is popped.
(set-logic ALL)
(set-option :produce-unsat-cores true)
(declare-fun r () Real)
(assert (> r 0))
(push)
(assert (! (< r 0) :named n))
(check-sat)
(get-unsat-core)
(pop)
(assert (! (< r 0.0) :named m))
(check-sat)
(get-unsat-core)
