; COMMAND-LINE: --bitblast=eager
; EXPECT: unsat
(set-logic QF_UFBV)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 4))
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
(assert (= x y))
(assert (not (= (f (f x)) (f (f y)))))
(check-sat)
