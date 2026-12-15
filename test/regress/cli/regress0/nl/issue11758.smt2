; EXPECT: sat
(set-logic QF_NIA)
(set-option :produce-models true)

(declare-const x Int)
(assert (= (mod (* (mod (+ x (mod (- 5) 2)) 2) (mod (+ x (mod 1 2)) 2)) 2) (mod 0 2)))
(check-sat)
