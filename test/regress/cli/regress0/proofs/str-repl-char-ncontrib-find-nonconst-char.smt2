; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(declare-const m Int)
(assert (not (= (str.replace (str.++ z z) (str.at y m) x) (str.++ (str.replace z (str.at y m) x) z))))
(check-sat)
