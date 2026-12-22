; EXPECT: unsat
(set-logic QF_SLIA)
(declare-fun x () String)
(assert (str.in_re x (re.union (re.range "a" "z") (str.to_re "_"))))
(assert (not (str.in_re x (re.++ (re.+ re.allchar) (re.union (str.to_re x) (re.comp re.none))))))
(check-sat)
