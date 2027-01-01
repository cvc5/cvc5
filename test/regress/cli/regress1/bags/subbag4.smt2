; REQUIRES: unrestricted-mode
(set-logic ALL)
(set-info :status unsat)
(declare-fun A () (Bag Int))
(assert (not (bag.subbag A A)))
(check-sat)
