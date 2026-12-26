; EXPECT: unsat
(set-logic ALL)
(declare-datatypes ((Pair 2)) ((par (T S) ((pair (first T) (second S))))))
(assert (distinct (pair 1 false) ((as pair (Pair Int Bool)) 1 false)))
(check-sat)
