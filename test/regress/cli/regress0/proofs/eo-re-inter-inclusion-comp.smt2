; EXPECT: unsat
(set-logic QF_S)
(declare-const y String)
(assert (str.in_re y (re.diff (str.to_re "ab") (re.comp (re.range "0" "9")))))
(check-sat)
