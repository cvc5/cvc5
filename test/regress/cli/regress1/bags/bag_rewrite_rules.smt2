; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const x Int)
(declare-const A (Bag Int))
; the rewrites of bags-map-bag-make, bags-fold-bag-make, bags-map-empty and
; bags-all-elim, each negated
(assert
 (or
  (not (= (bag.map (lambda ((y Int)) (+ y 1)) (bag x 2)) (bag (+ x 1) 2)))
  (not (= (bag.fold (lambda ((a Int) (b Int)) (+ a b)) 0 (bag x 2)) (* 2 x)))
  (not (= (bag.map (lambda ((y Int)) (+ y 1)) (as bag.empty (Bag Int)))
          (as bag.empty (Bag Int))))
  (not (= (bag.all (lambda ((y Int)) (> y 0)) A)
          (= (bag.filter (lambda ((y Int)) (> y 0)) A) A)))))
(check-sat)
