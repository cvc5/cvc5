; REQUIRES: unrestricted-mode
(set-logic ALL)
(set-info :status unsat)
(declare-fun A () (Bag Int))
(declare-fun x () Int)
(assert (= A (bag x 2)))
(assert (bag.subbag A (bag x 1)))
(check-sat)
