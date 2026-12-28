; REQUIRES: unrestricted-mode
; The unsat core leaves out the last assertion, which only mentions the sum.
; Without it the problem is still unsat, but not solved.
; DISABLE-TESTER: unsat-core
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const B (Bag Int))
; no finite, non-empty bag is its own image under x + 1: its sum would grow by its size
(assert (= B (bag.map (lambda ((x Int)) (+ x 1)) B)))
(assert (>= (bag.card B) 1))
; the sum of B has to be mentioned: the solver does not invent it
(assert (>= (bag.fold (lambda ((x Int) (r Int)) (+ r x)) 0 B) 0))
(check-sat)
