; REQUIRES: unrestricted-mode
; EXPECT: unsat
; Substituting y for x in (exists ((y U)) (Q x y)) would capture y, so the
; bag.map rewrite keeps the application of the lambda, and the proof does not
; use the rule bags-map-bag-make for it.
(set-logic HO_ALL)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun Q (U U) Bool)
(declare-const c U)
(declare-const d U)
(assert (P c))
(assert (Q c d))
(assert (forall ((y U))
  (! (=> (P y)
         (= (bag.map (lambda ((x U)) (exists ((y U)) (Q x y))) (bag y 1))
            (bag false 1)))
     :pattern ((P y)))))
(check-sat)
