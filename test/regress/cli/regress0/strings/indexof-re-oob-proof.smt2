; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const r RegLan)
(assert (or
  (not (= (str.indexof_re x r (+ (str.len x) 1)) (- 1)))
  (not (= (str.indexof_re x r (- (- (str.len x)) 1)) (- 1)))))
(check-sat)
