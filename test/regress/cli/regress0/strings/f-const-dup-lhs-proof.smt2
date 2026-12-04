; Proof of STRINGS_F_CONST whose explanation has two equalities with the same left hand side.
; EXPECT: unsat
(set-logic QF_UFSLIA)
(declare-fun f (Int) String)
(declare-const y String)
(declare-const z String)
(assert (= (str.++ (f 0) z z) (str.++ (f 1) "ab" "b")))
(assert (= (str.++ z (str.substr "" 2 1) "ab") (str.++ (f 1) z y)))
(assert (not (str.in_re (str.++ y y) (re.comp (str.to_re "ab")))))
(check-sat)
