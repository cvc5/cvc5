; REQUIRES: poly
; COMMAND-LINE: --mbqi
; EXPECT: unknown
(set-logic UFNRA)
(declare-fun c (Real) Bool)
(assert (forall ((z Real)) (or (c z) (not (= (* z z) 2.0)))))
(check-sat)
