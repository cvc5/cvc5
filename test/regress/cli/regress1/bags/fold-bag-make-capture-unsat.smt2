; REQUIRES: unrestricted-mode
; EXPECT: unsat
; Substituting y for x in (exists ((y U)) (Q x y)) would capture y, so the
; bag.fold rewrite keeps the application of the lambda, and the proof does not
; use the rule bags-fold-bag-make for it.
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
         (not (bag.fold (lambda ((x U) (b Bool)) (and b (exists ((y U)) (Q x y))))
                        true (bag y 1))))
     :pattern ((P y)))))
(check-sat)
