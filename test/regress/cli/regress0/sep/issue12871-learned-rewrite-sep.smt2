; REQUIRES: unrestricted-mode
; COMMAND-LINE: --learned-rewrite
; EXPECT: unsat
; --learned-rewrite is not supported with proofs or unsat cores.
; DISABLE-TESTER: unsat-core
; DISABLE-TESTER: proof
(set-logic QF_ALL)
(declare-heap (Int Int))
(assert (sep (pto 1 2) (pto 1 2) (pto 1 2)))
(assert (pto 1 2))
(check-sat)
