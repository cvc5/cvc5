; EXPECT: unsat
; EXPECT: (error "cannot get unsat assumptions unless in unsat mode.")
; EXIT: 1
(set-option :incremental true)
(set-option :produce-unsat-assumptions true)
(set-logic QF_UF)
(declare-const b Bool)
(check-sat-assuming (b (not b)))
(assert true)
(get-unsat-assumptions)
