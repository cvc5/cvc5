; REQUIRES: unrestricted-mode
; COMMAND-LINE: --dt-binary-split
; EXPECT: unsat
(set-logic QF_UFDTLIA)
(declare-datatype List ((nil) (cons (head Int) (tail List))))
(declare-const x List)
(declare-const y List)
(assert (not (= x nil)))
(assert (not (= y nil)))
(assert (= (head x) (head y)))
(assert (= (tail x) (tail y)))
(assert (not (= x y)))
(check-sat)
