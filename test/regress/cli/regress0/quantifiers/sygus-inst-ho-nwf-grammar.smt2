; REQUIRES: unrestricted-mode
; COMMAND-LINE: --sygus-inst
; EXPECT: unknown
(set-logic HO_ALL)
(declare-sort $ 0)
(assert (forall ((P (-> (-> $ $) Bool))) (or (exists ((X (-> $ $))) (P X)))))
(check-sat)
