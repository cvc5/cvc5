; COMMAND-LINE: --incremental --user-pat=strict --no-cbqi
; EXPECT: unsat
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun f (U U U) U)
(declare-fun p (U) Bool)
(declare-fun h (U) U)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(assert (forall ((x U)) (! (p (f x c x)) :pattern ((f x c x)))))
(assert (p (f b (h a) b)))
(assert (not (p (f a (h b) a))))
(assert (not (p (f b c a))))
(check-sat-assuming ((= (h b) c)))
(check-sat-assuming ((= a b)))
