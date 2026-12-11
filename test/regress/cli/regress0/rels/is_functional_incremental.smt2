; REQUIRES: unrestricted-mode
; COMMAND-LINE: --incremental
; COMMAND-LINE: --incremental --rels-functional-mode=pairs
; EXPECT: sat
; EXPECT: unsat
(set-logic ALL)
(declare-fun R () (Set (Tuple Int Int)))
(declare-fun S () (Set (Tuple Int Int)))
(push 1)
(assert (not (rel.is-functional R)))
(check-sat)
(pop 1)
(assert (not (rel.is-functional R)))
(assert (rel.is-functional S))
(assert (set.subset R S))
(check-sat)
