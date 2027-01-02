; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic QF_ALL)
(set-info :status unsat)
(declare-heap (Bool Bool))
(assert (= (as sep.nil Bool) false))
(assert sep.emp)
(assert (wand (sep (pto true false) sep.emp) false))
(check-sat)
