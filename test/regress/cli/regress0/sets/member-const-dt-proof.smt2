; EXPECT: unsat
; Requires deciding the equality of distinct datatype values in RARE reconstruction.
(set-logic QF_DTFS)
(declare-datatype D ((d1) (d2)))
(assert (set.member d2 (set.singleton d1)))
(check-sat)
