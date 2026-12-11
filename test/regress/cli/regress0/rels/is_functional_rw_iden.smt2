; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(declare-fun A () (Set (Tuple Int)))
(assert (not (rel.is-functional (rel.iden A))))
(check-sat)
