; REQUIRES: unrestricted-mode
; COMMAND-LINE: --no-cegqi --mbqi
; EXPECT: unknown
; REQUIRES: poly
; This benchmark is unsat, but MBQI must instantiate with a real algebraic
; number to show this, which is not supported (see wishue #143).
(set-logic NRA)
(set-info :status unsat)
(assert (forall ((x Real)) (or (< x 0.0) (not (= (* x x) 2.0)))))
(check-sat)
