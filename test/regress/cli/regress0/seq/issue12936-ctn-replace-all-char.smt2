; EXPECT: unsat
(set-logic ALL)
(declare-const xs (Seq Int))
(declare-const x Int)
(assert (seq.contains (seq.replace_all xs (seq.unit x) (as seq.empty (Seq Int))) (seq.unit x)))
(check-sat)
