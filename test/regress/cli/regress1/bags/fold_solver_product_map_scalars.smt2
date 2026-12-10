; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status sat)
(declare-const A (Bag Int))
(declare-const T (Bag (Tuple Int)))
; the map turns a bag of integers into a table, so the product is well-typed;
; the product of A itself with T would not be
(assert (= (bag.card (table.product (bag.map (lambda ((x Int)) (tuple x)) A) T)) 1))
(check-sat)
