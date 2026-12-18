; COMMAND-LINE: --incremental --user-pat=strict --no-cbqi
; EXPECT: unsat
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun f (U U) U)
(declare-fun g (U) U)
(declare-fun p (U U) Bool)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(declare-const d U)
(assert (forall ((x U) (y U)) (! (p x (f x (g y))) :pattern ((f x (g y))))))
(assert (not (p a (f a c))))
(assert (not (p b (f b d))))
(check-sat-assuming ((= (g a) d)))
(check-sat-assuming ((= (g b) c)))
