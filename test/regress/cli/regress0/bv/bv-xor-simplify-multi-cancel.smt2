; EXPECT: unsat
(set-logic QF_BV)
(declare-fun a () (_ BitVec 8))
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(declare-fun d () (_ BitVec 8))
(assert (or
  (not (= (bvxor a (bvnot a) b c (bvnot c)) b))
  (not (= (bvxor a (bvnot a) b c (bvnot c) d (bvnot d)) (bvnot b)))
  (not (= (bvxor a (bvnot a) b c (bvnot c) #x01) (bvxor b #x01)))))
(check-sat)
