; COMMAND-LINE: --mbqi
; EXPECT: unknown
; This is unsat since U has one element. We previously answered sat.
(set-logic AUFLIA)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun y0 () (Array U U))
(declare-fun y1 () (Array U U))
(assert (forall ((z U)) (= z a)))
(assert (not (= y0 y1)))
(check-sat)
