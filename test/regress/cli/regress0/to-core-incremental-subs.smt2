; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: unsat
; EXPECT: (
; EXPECT: a
; EXPECT: b
; EXPECT: )
; EXPECT: sat
; EXPECT: unsat
; EXPECT: (
; EXPECT: d
; EXPECT: c
; EXPECT: )
; See issue #13510. The equality x = 0 is a top-level substitution, but it must
; also be considered as an assertion, since x was used by the first check-sat.
(set-logic QF_LIA)
(set-option :produce-unsat-cores true)
(declare-const p Bool)
(declare-const x Int)

; x occurs in the definition of the skolem for the ite
(push)
(assert (! (> (ite p x 0) 5) :named a))
(check-sat)
(assert (! (= x 0) :named b))
(get-timeout-core)
(pop)

; x occurs in the assertion itself
(push)
(assert (! (> x 5) :named c))
(check-sat)
(assert (! (= x 0) :named d))
(get-timeout-core)
(pop)
