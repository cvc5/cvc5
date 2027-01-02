; COMMAND-LINE: --produce-models --check-models
; EXPECT: sat
(set-logic HO_ALL)
(set-info :status sat)
(declare-const A (Set Int))
(assert (= (set.card A) 2))
(assert (set.member 5 A))
(assert (set.member 7 A))
(assert (= (set.fold (lambda ((x Int) (acc Int)) (+ x acc)) 0 A) 12))
(check-sat)
