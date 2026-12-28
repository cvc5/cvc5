; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(define-fun sum ((x Int) (r Int)) Int (+ x r))
(assert (< (bag.fold sum 0 (bag.filter (lambda ((x Int)) (>= x 0)) A)) 0))
(check-sat)
