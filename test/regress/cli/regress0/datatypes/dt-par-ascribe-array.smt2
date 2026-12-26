; EXPECT: unsat
(set-logic ALL)
(declare-datatypes ((Pair 2)) ((par (T S) ((pair (first T) (second S))))))
(declare-const a (Array (Pair Int Bool) Int))
(assert (not (= (select (store a (pair 1 false) 5) ((as pair (Pair Int Bool)) 1 false)) 5)))
(check-sat)
