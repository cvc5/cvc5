; EXPECT: unsat
(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (not (= (str.replace_re x (re.* (str.to_re "b")) y) (str.++ y x))))
(check-sat)
