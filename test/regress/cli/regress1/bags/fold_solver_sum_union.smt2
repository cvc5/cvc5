; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(declare-const B (Bag Int))
(define-fun sum ((x Int) (r Int)) Int (+ x r))
(assert (not (= (bag.fold sum 0 (bag.union_disjoint A B)) (+ (bag.fold sum 0 A) (bag.fold sum 0 B)))))
(check-sat)
