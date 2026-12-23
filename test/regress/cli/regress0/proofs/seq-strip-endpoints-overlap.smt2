; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const a (Seq Int))
(assert (seq.contains (seq.++ (seq.unit 1) (seq.unit 1) a) (seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 2))))
(assert (not (seq.contains (seq.++ (seq.unit 1) a) (seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 2)))))
(check-sat)
