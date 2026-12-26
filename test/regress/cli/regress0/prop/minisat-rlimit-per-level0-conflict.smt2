; COMMAND-LINE: --incremental --rlimit-per=100
; DISABLE-TESTER: unsat-core
; EXPECT: unsat
; EXPECT: unsat
; The per-query resource limit runs out before the SAT search starts, but the
; first propagation round already refutes the assertions at decision level 0.
; That refutation must be kept: previously the first check-sat answered
; unknown and the conflict was forgotten, so the second one answered sat.
; (With unsat cores the assertions are assumptions and the first check-sat may
; legitimately answer unknown, hence the unsat-core tester is disabled.)
(set-logic QF_LIA)
(declare-fun a () Int)
(declare-fun b () Int)
(assert (< a b))
(assert (< b a))
(check-sat)
(check-sat)
