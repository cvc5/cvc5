; REQUIRES: unrestricted-mode
; The conclusion of bags_filter_down applies the lambda by substitution, so
; that the proof is first-order: the body of the lambda with x for y, rather
; than ((lambda ((y Int)) ...) x).
(set-logic HO_ALL)
(set-info :status unsat)
(declare-fun A () (Bag Int))
(declare-fun x () Int)
(assert (bag.member x (bag.filter (lambda ((y Int)) (> y 5)) A)))
(assert (< x 3))
(check-sat)
