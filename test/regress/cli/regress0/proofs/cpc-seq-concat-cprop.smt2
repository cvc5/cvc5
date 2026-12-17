; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(declare-const c (Seq Int))
(assert (= (seq.++ a (seq.unit 1) (seq.unit 2) b) (seq.++ (seq.unit 3) (seq.unit 4) (seq.unit 1) c)))
(assert (not (= a (as seq.empty (Seq Int)))))
(assert (not (seq.prefixof (seq.++ (seq.unit 3) (seq.unit 4)) a)))
(check-sat)
