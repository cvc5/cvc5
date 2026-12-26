; The value chosen for the equivalence class of (seq.unit t) is the term
; (seq.extract (seq.unit t) 0 1), where t is (set.choose (as set.empty (Set Int))).
; Model construction must not recurse forever.
(set-logic QF_SLIAFS)
(set-info :status sat)
(declare-const e0 Int)
(assert (= (seq.unit e0) (seq.extract (seq.unit (set.choose (as set.empty (Set Int)))) 0 1)))
(check-sat)
