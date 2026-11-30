; REQUIRES: unrestricted-mode
; (table.project A) is eliminated by bags-table-project-elim into a bag.map
; of a projection that keeps every column, which is injective, so its
; multiplicities follow from bags_map_up_injective.
(set-logic HO_ALL)
(set-info :status unsat)
(declare-fun A () (Table Int Int))
(assert (bag.member (tuple 1 2) A))
(assert (not (bag.member (tuple 2 1) ((_ table.project 1 0) A))))
(check-sat)
