; EXPECT: (forall ((x Int)) (! (P x) :pattern ((g x))))
; EXPECT: (forall ((x Int) (y Int)) (! (or (not (= x y)) (P 5)) :pattern ((g x) (g y))))
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun g (Int) Int)
; Eliminate y by its lower bound and keep the trigger on x.
(simplify (forall ((x Int) (y Int))
  (! (=> (>= y 1) (P x)) :pattern ((g x)))))
; Skip the equality on the trigger variables and eliminate z.
(simplify (forall ((x Int) (y Int) (z Int))
  (! (=> (and (= x y) (= z 5)) (P z)) :pattern ((g x) (g y)))))
