; Static preprocessing rewrite of an equality with a constant sequence of different length.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const u (Seq Int))
(assert (= (seq.extract u 0 1) (seq.++ (seq.unit 1) (seq.unit 2))))
(check-sat)
