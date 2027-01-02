; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (or
  (not (= (str.replace (str.++ x "abab") "ab" y)
          (str.++ (str.replace (str.++ x "ab") "ab" y) "ab")))
  (not (= (str.replace (str.++ x "cabcab" z) "ab" y)
          (str.++ (str.replace (str.++ x "cab") "ab" y) "cab" z)))
  (not (= (str.replace (str.++ x z "ab" z "ab") (str.++ z "ab") y)
          (str.++ (str.replace (str.++ x z "ab") (str.++ z "ab") y) z "ab")))))
(check-sat)
