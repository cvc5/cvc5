; REQUIRES: unrestricted-mode
; COMMAND-LINE: --bv-static-learn-pow2
; EXPECT: unsat
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(declare-const z (_ BitVec 8))
(assert (= (bvadd (bvshl #x01 x) (bvshl #x01 y)) (bvshl #x01 z)))
(assert (not (= (bvshl #x01 x) #x00)))
(assert (not (= (bvshl #x01 y) #x00)))
(assert (not (= (bvshl #x01 x) (bvshl #x01 y))))
(check-sat)
