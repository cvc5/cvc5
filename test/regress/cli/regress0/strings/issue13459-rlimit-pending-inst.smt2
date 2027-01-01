; COMMAND-LINE: --incremental
; EXPECT: unknown
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; The first check-sat is interrupted while adding instantiations for the
; quantified formulas introduced by reductions. The instantiations recorded so
; far must not be lost, otherwise the later calls would answer sat.
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.len x) 1))
(assert (= (str.len y) 1))
(assert (str.contains (str.++ (str.to_lower x) (str.to_lower y)) "A"))
(set-option :reproducible-resource-limit 2300)
(check-sat)
(set-option :reproducible-resource-limit 0)
(push 1)
(check-sat)
(pop 1)
(check-sat)
(check-sat)
