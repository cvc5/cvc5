; EXPECT: sat
(set-logic QF_SLIA)
(declare-const c String)
(assert (not (= "AB" (str.replace_all c "B" "A"))))
(assert (str.<= "AB" (str.replace_all c "B" "A")))
(check-sat)
