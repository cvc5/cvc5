; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const s String)
(declare-const t String)
(declare-const r String)
(assert (str.contains s t))
(assert (str.contains t r))
(assert (not (str.contains s r)))
(check-sat)
