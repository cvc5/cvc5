; Static preprocessing rewrite of an equality with a constant sequence with a clashing prefix.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const u (Seq Int))
(assert (= (seq.++ (seq.unit 1) u) (seq.++ (seq.unit 0) (seq.unit 1))))
(check-sat)
