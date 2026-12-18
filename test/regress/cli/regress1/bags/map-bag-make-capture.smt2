; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find
; EXPECT: sat
; The bag.map rewrite applies the lambda to y. Substituting y for x in
; (exists ((y U)) (Q x y)) would capture y, giving (exists ((y U)) (Q y y)),
; which is false, and the answer unsat.
(set-logic HO_ALL)
(declare-sort U 0)
(declare-fun Q (U U) Bool)
(assert (forall ((y U)) (exists ((z U)) (Q y z))))
(assert (forall ((y U)) (not (Q y y))))
(assert (forall ((y U))
  (= (bag.map (lambda ((x U)) (exists ((y U)) (Q x y))) (bag y 1))
     (bag true 1))))
(check-sat)
