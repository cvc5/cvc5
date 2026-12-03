; EXPECT: unsat
(set-logic QF_LIRA)
(declare-const r Real)
(assert (not (= (/ r (to_real 3)) (* r (/ 1 3)))))
(check-sat)
