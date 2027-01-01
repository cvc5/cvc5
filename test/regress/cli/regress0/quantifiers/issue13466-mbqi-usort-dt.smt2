; COMMAND-LINE: --mbqi
; EXPECT: unsat
(set-logic UFDT)
(declare-sort U 0)
(declare-datatypes ((D 0)) (((C (s U)))))
(declare-fun a () U)
(declare-fun y0 () D)
(declare-fun y1 () D)
(assert (forall ((z U)) (= z a)))
(assert (not (= y0 y1)))
(check-sat)
