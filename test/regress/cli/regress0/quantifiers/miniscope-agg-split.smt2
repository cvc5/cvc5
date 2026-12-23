; COMMAND-LINE: --miniscope-quant=agg
; EXPECT: unsat
; Aggressive miniscoping of forall s m. (A(s,m) or B(s) or C(s)) must be
; justified by a proof.
(set-logic LIA)
(declare-const t Int)
(assert (forall ((s Int) (m Int)) (or (not (= (+ (* 3 m) s) t)) (< s 0) (>= s 3))))
(check-sat)
