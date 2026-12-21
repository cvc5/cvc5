; REQUIRES: poly
; COMMAND-LINE: --mbqi
; EXPECT: unsat
; DISABLE-TESTER: cpc
; MBQI instantiates with real algebraic numbers here, which cannot be
; expressed in external proof formats (see wishue #143).
(set-logic UFNRA)
(declare-fun c (Real) Bool)
(assert (forall ((z Real)) (or (c z) (not (= (* z z) 2.0)))))
(assert (not (c 1.0)))
(assert (forall ((z Real)) (or (not (c z)) (< z 0.0))))
(check-sat)
