; COMMAND-LINE: --produce-proofs --check-unsat-cores
; COMMAND-LINE: --check-unsat-cores
; EXPECT: unsat
; The UF symmetry breaker sends lemmas during presolve that are not consequences
; of the assertions. It must be disabled by default when unsat cores are
; produced from proofs, otherwise the core below is the satisfiable set
; {A3, A4, A6, A7, A8} and --check-unsat-cores fails.
(set-option :produce-unsat-cores true)
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun f (U) U)
(assert (! (or (= (f a) a) (= (f a) b) (= (f a) c)) :named A1))
(assert (! (or (= (f b) a) (= (f b) b) (= (f b) c)) :named A2))
(assert (! (or (= (f c) a) (= (f c) b) (= (f c) c)) :named A3))
(assert (! (not (= (f a) a)) :named A4))
(assert (! (not (= (f b) b)) :named A5))
(assert (! (not (= (f c) c)) :named A6))
(assert (! (distinct (f a) (f b) (f c)) :named A7))
(assert (! (= (f (f a)) a) :named A8))
(assert (! (= (f (f b)) b) :named A9))
(assert (! (= (f (f c)) c) :named A10))
(check-sat)
