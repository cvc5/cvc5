; COMMAND-LINE: --strings-alpha-card=1
; EXPECT: unsat
; The unsat proof uses STRINGS_CARDINALITY, which is not yet supported in proofs.
; DISABLE-TESTER: proof
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= (str.len x) 1))
(assert (= (str.len y) 1))
(assert (not (= x y)))
(check-sat)
