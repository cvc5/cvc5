; REQUIRES: unrestricted-mode
; COMMAND-LINE: --uf-lambda-qe
; EXPECT: unsat
(set-logic HO_ALL)
(assert (exists ((a Real) (b Real))
  (and (< a b) (<= 0.0 b)
       (= (lambda ((x Real)) (< x a)) (lambda ((x Real)) (< x b))))))
(check-sat)
