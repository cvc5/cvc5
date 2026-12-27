; REQUIRES: unrestricted-mode
; COMMAND-LINE: --cegqi-nested-qe
; EXPECT: unsat
(set-logic LRA)
(assert (exists ((u Real))
  (and (<= u 0.0)
       (forall ((x Real))
         (=> (>= x 0.0)
             (exists ((y Real)) (and (<= 0.0 y) (<= y x) (< y u))))))))
(check-sat)
