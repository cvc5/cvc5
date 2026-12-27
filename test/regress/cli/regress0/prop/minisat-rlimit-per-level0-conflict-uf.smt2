; COMMAND-LINE: --incremental --rlimit-per=100
; DISABLE-TESTER: unsat-core
; EXPECT: unsat
; EXPECT: unsat
; QF_UF variant of minisat-rlimit-per-level0-conflict.smt2:
; f(f(f(a))) = f(f(b)) = f(a) = b, so c = b. Previously the first check-sat
; answered unknown (resourceout) and the second one answered sat.
(set-logic QF_UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(declare-fun f (U) U)
(assert (= (f a) b))
(assert (= (f b) a))
(assert (= (f (f (f a))) c))
(assert (not (= c b)))
(check-sat)
(check-sat)
