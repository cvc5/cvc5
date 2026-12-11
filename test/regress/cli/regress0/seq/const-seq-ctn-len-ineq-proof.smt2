; Rewrite CTN_LEN_INEQ on a constant sequence, proven via str-eq-len-false.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const u (Seq Int))
(assert (seq.contains (seq.extract u 0 1) (seq.++ (seq.unit 1) (seq.unit 2))))
(check-sat)
