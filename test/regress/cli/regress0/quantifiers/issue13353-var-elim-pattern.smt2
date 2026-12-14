; COMMAND-LINE: --incremental
; EXPECT: unknown
; EXPECT: unsat
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-const a Int)
(assert (forall ((x Int) (y Int))
  (! (=> (= y (- x 1)) (= (f y) (f x)))
     :pattern ((f x) (f y)))))
(assert (not (= (f a) 0)))
(check-sat)
; The original multi-trigger should fire once both terms are present.
(assert (= (f (- a 1)) 0))
(check-sat)
