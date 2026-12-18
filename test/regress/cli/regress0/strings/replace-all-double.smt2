; EXPECT: unsat
(set-logic QF_S)
(declare-const x String)
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b")))))
(assert (= (str.replace_all x "a" "aa") (str.replace_all x "b" "bb")))
(check-sat)
