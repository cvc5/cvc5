; REQUIRES: unrestricted-mode
; COMMAND-LINE: --sygus-inst -q
; EXPECT: sat
(set-logic HO_ALL)
(declare-fun t ((-> Bool Bool)) Bool)
(assert (forall ((P (-> Bool Bool))) (t P)))
(check-sat)
