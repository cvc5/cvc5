; EXPECT: (forall ((x Int)) (! (P x) :pattern ((g x))))
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun g (Int) Int)
; Eliminate y by its lower bound and keep the trigger on x.
(simplify (forall ((x Int) (y Int))
  (! (=> (>= y 1) (P x)) :pattern ((g x)))))
