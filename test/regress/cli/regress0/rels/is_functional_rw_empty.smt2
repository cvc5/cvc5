; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(assert (not (rel.is-functional (as set.empty (Set (Tuple Int Int))))))
(check-sat)
