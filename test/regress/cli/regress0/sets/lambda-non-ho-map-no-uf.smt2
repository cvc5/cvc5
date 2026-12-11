; REQUIRES: unrestricted-mode
; Lambdas belong to the theory of UF, which is not in the logic.
(set-logic QF_LIAFS)
(set-info :status unsat)
(declare-const S (Set Int))
(assert (set.member 0 (set.map (lambda ((x Int)) (+ x 1)) S)))
(assert (set.subset S (set.singleton 5)))
(check-sat)
