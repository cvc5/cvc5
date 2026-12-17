; Rewrite IDOF_FIND on a constant sequence prefix, requires evaluating sequence operators in RARE reconstruction.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const u (Seq Int))
(assert (not (= (seq.indexof (seq.++ (seq.unit 1) (seq.unit 2) u) (seq.unit 2) 0) 1)))
(check-sat)
