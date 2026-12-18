; REQUIRES: unrestricted-mode
(set-logic ALL)
(set-info :status sat)
(declare-fun A () (Bag Int))
(declare-fun B () (Bag Int))
(assert (not (bag.subbag A B)))
(assert (bag.subbag B A))
(check-sat)
