; EXPECT: sat
(set-logic ALL)
(declare-const a (_ BitVec 64))
(assert (bvult a (bvurem #x1111111111111111 a)))
(check-sat)
