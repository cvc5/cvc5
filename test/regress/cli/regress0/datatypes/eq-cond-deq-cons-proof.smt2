; EXPECT: unsat
; Requires deciding the equality of distinct constructors r and g in RARE reconstruction.
(set-logic QF_DT)
(declare-datatypes ((C2 0)) (((r) (g))))
(declare-const co C2)
(assert (= (= co r) (= co g)))
(check-sat)
