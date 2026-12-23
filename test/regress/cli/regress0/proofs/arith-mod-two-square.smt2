; DISABLE-TESTER: alethe
; EXPECT: unsat
(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (or
  (not (= (mod (* x x) 2) (mod x 2)))
  (not (= (mod (* x y y z) 2) (mod (* x y z) 2)))
  (not (= (mod (+ x (* y y y) (* z z)) 2) (mod (+ x y z) 2)))
))
(check-sat)
