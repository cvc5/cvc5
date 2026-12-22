; Proof of STRINGS_I_CYCLE, which moreover requires evaluating seq.update.
; EXPECT: unsat
(set-logic QF_UFSLIA)
(declare-const s (Seq Int))
(declare-const t (Seq Int))
(declare-const u (Seq Int))
(declare-const i Int) (declare-const j Int) (declare-const k Int) (declare-const b Bool)
(assert (seq.contains (seq.++ (seq.unit 3) (seq.unit 2) (seq.unit 1)) (ite b (seq.++ (seq.++ (seq.unit 1) u) s) (seq.++ (seq.unit 2) (seq.unit 1) (seq.unit 2)))))
(assert (or (= (seq.unit (seq.len (seq.update u k s))) (seq.update (seq.extract (seq.update (seq.unit 1) j u) i k) (seq.nth (as seq.empty (Seq Int)) (seq.nth t i)) (seq.rev s))) (= (seq.extract (seq.extract (seq.unit 1) 1 (seq.nth u 0)) k (seq.len (seq.extract (seq.++ (seq.unit 1) (seq.unit 2)) 2 j))) (seq.unit 1))))
(check-sat)
