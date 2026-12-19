; COMMAND-LINE: --incremental --produce-models --produce-unsat-assumptions --sat-solver=minisat --rlimit-per=2050
; SCRUBBER: grep -v -E '.*'
; EXIT: 0
(set-logic ALL)
(declare-datatypes ((E1 0)) (((E1_v0) (E1_v1) (E1_v2))))
(declare-datatypes ((P1 2)) ((par (T0 T1) ((P1_0) (P1_1) (P1_2 (P1_f2_0 E1) (P1_f2_1 T0))))))
(declare-const c1 Bool)
(declare-const c37 (Array (P1 Real Real) Bool))
(declare-const c38 (Array (P1 Real Real) Bool))
(assert (set.subset (set.inter (set.singleton (store c38 (as P1_0 (P1 Real Real)) c1)) (set.singleton c38)) (set.union (set.singleton (store c38 ((as P1_2 (P1 Real Real)) E1_v1 (P1_f2_1 (as P1_0 (P1 Real Real)))) true)) (set.singleton c37))))
(check-sat-assuming (true))
(check-sat)
