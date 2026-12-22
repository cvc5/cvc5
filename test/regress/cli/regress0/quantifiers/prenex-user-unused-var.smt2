; Prenexing with --prenex-quant-user a nested quantified formula with patterns
; and an unused variable.
; COMMAND-LINE: --prenex-quant-user
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun g (U) U)
(declare-fun s (U) Bool)
(declare-fun p (U) Bool)
(declare-const u U)
(assert (forall ((x0 U)) (or (forall ((x2 U) (x5 U)) (! (and (s x2) (p x0)) :no-pattern (g x2))) (p x0))))
(assert (not (p u)))
(check-sat)
