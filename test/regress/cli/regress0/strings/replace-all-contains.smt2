; EXPECT: unsat
(set-logic QF_S)
(declare-const x String)
(assert (str.contains x "pp"))
(assert (= (str.replace_all x "p" "A") "ABABABABABABABAB"))
(check-sat)
