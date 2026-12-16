; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(declare-const w String)
(assert (or
  (not (= (str.replace x (str.++ "a" (str.substr y 0 (+ (str.len x) 5))) z)
          (str.replace x (str.++ "a" (str.substr y 0 (str.len x))) z)))
  (not (= (str.replace x (str.substr w 0 (+ (str.len x) 5)) z)
          (str.replace x (str.substr w 0 (+ (str.len x) 1)) z)))))
(check-sat)
