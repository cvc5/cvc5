; DISABLE-TESTER: alethe
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-fun x () String)
(declare-fun y () String)
(declare-fun z () String)
(assert (or
  (not (= (str.<= (str.++ x y z) (str.++ x z y)) (str.<= (str.++ y z) (str.++ z y))))
  (not (= (str.<= (str.++ x y "A" z) (str.++ x y)) false))
  (not (str.<= (str.++ x y) (str.++ x y z)))
))
(check-sat)
