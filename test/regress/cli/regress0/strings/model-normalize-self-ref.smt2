; The value chosen for the equivalence class of (seq.unit t) is the term
; (seq.extract (seq.unit t) 0 1), which contains (seq.unit t) itself, where t
; is an out-of-bounds seq.nth. Model construction must not recurse forever.
(set-logic QF_SLIA)
(set-info :status sat)
(declare-const e0 Int)
(assert (seq.prefixof (seq.unit e0) (seq.unit (seq.nth (as seq.empty (Seq Int)) 0))))
(check-sat)
