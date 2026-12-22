; EXPECT: unsat
; iteConstant lemma with an EQUAL condition and the shape of a flipped min/max lemma
(set-logic QF_LIA)
(declare-fun z () Int)
(assert (>= z 3))
(assert (< (ite (= z 3) 3 z) 3))
(check-sat)
