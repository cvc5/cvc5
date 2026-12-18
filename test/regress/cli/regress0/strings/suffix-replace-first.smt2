; EXPECT: unsat
(set-logic QF_S)
(set-info :status unsat)
(declare-const x String)
(assert (distinct (str.suffixof (str.replace x "a" "") x)
                  (or (not (str.contains x "a")) (str.prefixof "a" x))))
(check-sat)
