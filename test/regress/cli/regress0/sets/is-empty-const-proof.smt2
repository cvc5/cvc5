; EXPECT: unsat
(set-logic QF_UFLIAFS)
(assert (set.is_empty (set.union (set.singleton 0) (set.singleton 1))))
(check-sat)
