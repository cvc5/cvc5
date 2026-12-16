; EXPECT: unsat
; The final y already occurs between x and z.
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(declare-const r String)
(assert (not (= (str.replace (str.++ x y z y) "a" r)
                (str.++ (str.replace (str.++ x y z) "a" r) y))))
(check-sat)
