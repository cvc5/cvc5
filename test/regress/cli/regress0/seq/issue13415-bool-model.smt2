; EXPECT: sat
(set-logic ALL)
(declare-const s (Set (Seq Bool)))
(declare-const a (Seq Bool))
(declare-const b (Seq Bool))
(assert (set.member (seq.unit true) s))
(assert (not (= (seq.unit false) b)))
(assert (not (= a (as seq.empty (Seq Bool)))))
(check-sat)
