; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.suffixof (str.++ y x "ab") (str.from_int (str.len x))))
(check-sat)
