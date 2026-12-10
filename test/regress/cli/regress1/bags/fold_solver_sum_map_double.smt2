; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(define-fun sum ((x Int) (r Int)) Int (+ x r))
(assert (not (= (bag.fold sum 0 (bag.map (lambda ((x Int)) (* 2 x)) A)) (* 2 (bag.fold sum 0 A)))))
(check-sat)
