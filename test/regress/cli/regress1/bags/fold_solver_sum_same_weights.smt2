; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(assert (not (= (bag.fold (lambda ((x Int) (r Int)) (+ r (* 2 x))) 0 A)
                (bag.fold (lambda ((x Int) (r Int)) (+ x (+ x r))) 0 A))))
(check-sat)
