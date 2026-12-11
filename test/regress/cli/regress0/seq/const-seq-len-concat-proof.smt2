; Length of a concatenation containing a constant sequence, requires evaluating (seq.len [1,2]) in RARE reconstruction.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const u (Seq Int))
(declare-const v (Seq Int))
(assert (< (seq.len (seq.++ u (seq.unit 1) (seq.unit 2) v)) 2))
(check-sat)
