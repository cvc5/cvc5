; REQUIRES: unrestricted-mode
; EXPECT: sat
; DISABLE-TESTER: model
(set-logic QF_ALL)
(set-info :status sat)
(declare-heap (Int Int))
(declare-const a Int)
(assert (or (= a 1) (= a 2)))
(assert (pto a 99))
(assert (wand (sep (pto a 99) sep.emp) false))
(check-sat)
