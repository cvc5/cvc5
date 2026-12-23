; COMMAND-LINE: --miniscope-quant-user
; EXPECT: unsat
; Removing unused variables keeps y, which occurs only in a pattern; this
; must be justified by a proof.
(set-logic UF)
(declare-sort U 0)
(declare-fun g (U) U)
(declare-fun h (U) U)
(declare-fun p (U) Bool)
(declare-const u U)
(assert (forall ((x U) (y U) (z U)) (! (p x) :pattern ((g x)) :pattern ((h y)))))
(assert (not (p u)))
(check-sat)
