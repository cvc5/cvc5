; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
; adding 1 to every element adds the number of elements to the sum
(assert (distinct (bag.fold (lambda ((x Int) (r Int)) (+ r x)) 0 (bag.map (lambda ((x Int)) (+ x 1)) A))
                  (+ (bag.fold (lambda ((x Int) (r Int)) (+ r x)) 0 A) (bag.card A))))
(check-sat)
