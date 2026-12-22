; EXPECT: unsat
; iteConstant lemma with the shape of a flipped min/max lemma
(set-logic QF_LIA)
(declare-fun z () Int)
(assert (>= z 1))
(assert (< (ite (>= z 0) 0 z) 0))
(check-sat)
