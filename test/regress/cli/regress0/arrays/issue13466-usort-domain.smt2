; SCRUBBER: grep -E "sat|cardinality"
; EXPECT: sat
; EXPECT: ; cardinality of U is 2
; The arrays use two values of U, although U has one equivalence class.
(set-logic QF_AUFLIA)
(set-option :produce-models true)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun p (U) Bool)
(declare-fun y0 () (Array U Bool))
(declare-fun y1 () (Array U Bool))
(declare-fun y2 () (Array U Bool))
(assert (distinct y0 y1 y2))
(assert (p a))
(check-sat)
(get-model)
