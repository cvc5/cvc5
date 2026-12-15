; COMMAND-LINE: --check-models
; REQUIRES: unrestricted-mode
; The fold over R starts from (bag.fold f 0 R). Where R and A are both empty,
; that fold is congruent to (bag.fold f 0 A), so the two are equal there only.
; Using the value of the fold over A outside that branch gave a wrong unsat.
(set-logic HO_ALL)
(set-info :status sat)
(declare-const A (Bag Int))
(declare-const R (Bag Int))
(declare-const e Int)
(define-fun f ((x Int) (r Int)) Int (+ r (* 2 x)))
(assert (distinct (bag.count 2 A) (bag.fold f 0 (bag.union_disjoint A A))))
(assert (or (= A (as bag.empty (Bag Int)))
            (and (= A (bag.union_disjoint R (bag e 1)))
                 (= (bag.count 2 R) (bag.fold f 0 (bag.union_disjoint R R))))))
(assert (or (= R (as bag.empty (Bag Int))) (not (= R (as bag.empty (Bag Int))))))
(check-sat)
