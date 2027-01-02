; EXPECT: sat
(set-logic QF_SLIA)
(set-info :status sat)
(declare-fun x () String)
(assert (str.in_re x (re.* (str.to_re "ab"))))
(assert (not (str.in_re x (re.* (re.union (str.to_re "a") (str.to_re "bc"))))))
(check-sat)
