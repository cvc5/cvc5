; COMMAND-LINE: --check-models
; EXPECT: sat
; The sequence arguments of seq.nth must be considered in the care graph.
; Otherwise x is assigned (seq.unit 0) although it is in a different
; equivalence class than the constant (seq.unit 0), and the out-of-bounds
; terms (seq.nth x 1) and (seq.nth (seq.unit 0) 1) get different values,
; which leads to a model that does not satisfy the assertions.
(set-logic QF_SLIA)
(declare-const x (Seq Int))
(declare-const y (Seq Int))
(declare-const i0 Int)
(declare-const i1 Int)
(assert (< (seq.nth (seq.unit 0) (ite (< i1 0) i1 1)) i0))
(assert (distinct (as seq.empty (Seq Int)) y (seq.extract x i1 (seq.nth x 1))))
(check-sat)
