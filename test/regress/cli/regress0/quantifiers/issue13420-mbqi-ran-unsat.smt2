; REQUIRES: poly
; COMMAND-LINE: --mbqi
; EXPECT: unknown
; This benchmark is unsat, but MBQI must instantiate with real algebraic numbers
; to show this, which is not supported (see wishue #143).
(set-logic UFNRA)
(declare-fun c (Real) Bool)
(assert (forall ((z Real)) (or (c z) (not (= (* z z) 2.0)))))
(assert (not (c 1.0)))
(assert (forall ((z Real)) (or (not (c z)) (< z 0.0))))
(check-sat)
