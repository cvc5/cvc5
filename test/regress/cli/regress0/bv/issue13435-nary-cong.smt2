; EXPECT: sat
(set-logic QF_BV)
(set-info :status sat)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(declare-const z (_ BitVec 32))
(assert (= (bvadd x y) (bvmul x y)))
(assert (not (= (bvadd x y z) (bvmul x y z))))
(check-sat)
