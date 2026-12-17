; REQUIRES: unrestricted-mode
; The parser accepts lambdas in logics with sets, even if the logic does not
; include UF, which is enabled internally since sets require it.
(set-logic QF_LIAFS)
(set-info :status unsat)
(declare-const S (Set Int))
(assert (set.member 0 (set.map (lambda ((x Int)) (+ x 1)) S)))
(assert (set.subset S (set.singleton 5)))
(check-sat)
