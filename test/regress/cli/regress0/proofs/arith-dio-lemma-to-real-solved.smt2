; EXPECT: unsat
(set-logic QF_NIRA)
(declare-fun x0 () Int)
(declare-fun b () Bool)
(assert (= (to_real (ite b 1 10)) (* 3.0 (to_real x0))))
(check-sat)
