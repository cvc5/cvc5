; Proof of STRINGS_N_ENDPOINT_EQ where the remainder must be stripped from the opposite end.
; EXPECT: unsat
(set-logic QF_UFSLIA)
(declare-fun f (Int) String)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (= (f 0) (str.++ x (str.replace "B" y "B") z)))
(assert (= (f 0) (str.++ x "A" z)))
(check-sat)
