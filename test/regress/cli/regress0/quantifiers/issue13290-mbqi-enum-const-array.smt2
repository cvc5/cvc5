; REQUIRES: unrestricted-mode
; COMMAND-LINE: --mbqi --mbqi-enum
; EXPECT: unsat
(set-logic ABV)
(declare-fun c () (Array (_ BitVec 64) (Array (_ BitVec 64) (_ BitVec 32))))
(assert (forall ((v (Array (_ BitVec 64) (_ BitVec 32)))) (= c (store c (_ bv0 64) v))))
(check-sat)
