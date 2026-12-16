; Proof of the strings preprocessing rewrite EQ_NCTN, which relies on
; CTN_CONCAT_COM_NON_CTN with a string constant of length > 1.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const n Int)
(assert (= (str.++ x "ba") (str.++ "a" (str.substr "b" n 1))))
(check-sat)
