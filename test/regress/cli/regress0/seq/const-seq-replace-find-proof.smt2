; Rewrite RPL_CONST_FIND on a constant sequence prefix, requires evaluating sequence operators in RARE reconstruction.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const u (Seq Int))
(declare-const v (Seq Int))
(assert (= v (seq.replace (seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 3) u) (seq.unit 2) (seq.unit 5))))
(assert (not (= v (seq.++ (seq.unit 1) (seq.unit 5) (seq.unit 3) u))))
(check-sat)
