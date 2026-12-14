; EXPECT: unsat
(set-logic QF_BV)
(declare-fun x () (_ BitVec 8))
(declare-fun y () (_ BitVec 8))
(declare-fun z () (_ BitVec 11))
(define-fun c () (_ BitVec 11) (concat #b1 #b0 #b1 #b0 ((_ extract 6 6) x) ((_ extract 5 5) x) ((_ extract 4 4) x) ((_ extract 3 3) x) ((_ extract 2 2) x) ((_ extract 1 1) x) ((_ extract 7 7) y)))
(assert (not (= (bvmul z c) (bvmul c z))))
(check-sat)
