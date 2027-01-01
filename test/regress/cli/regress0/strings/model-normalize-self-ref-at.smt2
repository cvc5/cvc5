; The cycle of model-normalize-self-ref.smt2, reached through seq.at and an
; out-of-bounds seq.nth on a variable that is the empty sequence.
(set-logic QF_SLIA)
(set-info :status sat)
(declare-const x (Seq Int))
(declare-const e0 Int)
(assert (= x (as seq.empty (Seq Int))))
(assert (= (seq.unit e0) (seq.at (seq.unit (seq.nth x 0)) 0)))
(check-sat)
