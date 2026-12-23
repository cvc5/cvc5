; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const a (Seq Int))
(declare-const b (Seq Int))
(assert (= (seq.++ a (seq.unit 0)) (seq.++ (seq.unit 1) b)))
(assert (not (= a (as seq.empty (Seq Int)))))
(assert (not (= (seq.nth a 0) 1)))
(check-sat)
