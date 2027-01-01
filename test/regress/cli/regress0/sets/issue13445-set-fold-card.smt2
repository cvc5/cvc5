; COMMAND-LINE: --produce-models --check-models
; EXPECT: unsat
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Set Int))
(assert (= (set.card A) 1))
(assert (set.member 5 A))
(assert (= (set.fold (lambda ((x Int) (acc Int)) (+ x acc)) 0 A) 10))
(check-sat)
