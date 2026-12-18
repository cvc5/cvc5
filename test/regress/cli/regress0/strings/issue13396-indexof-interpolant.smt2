; EXPECT: fail
(set-logic ALL)
(set-option :produce-interpolants true)
(declare-const x Int)
(declare-const t String)
(get-interpolant I (= 0 (str.indexof (str.++ t t) (str.++ t t) (* x x))))
