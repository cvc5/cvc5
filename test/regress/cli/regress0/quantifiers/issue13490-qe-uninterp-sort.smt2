; EXPECT: (exists ((x U) (y U)) (and p (not (= x y))))
; EXPECT: (exists ((x U) (y U)) (and p (not (= x y))))
; EXPECT: (exists ((x U)) (not (= a x)))
; EXPECT: (exists ((x D) (y D)) (and p (not (= x y)) (not (= nil x)) (not (= nil y))))
; EXPECT: p
; EXPECT: (P a)
; COMMAND-LINE: --incremental
(set-logic ALL)
(declare-sort U 0)
(declare-datatype D ((mk (sel U)) (nil)))
(declare-const p Bool)
(declare-const a U)
(declare-fun P (U) Bool)
; These are not equivalent to a quantifier-free formula, since their truth value
; depends on the cardinality of U.
(get-qe (exists ((x U) (y U)) (and p (not (= x y)))))
(get-qe-disjunct (exists ((x U) (y U)) (and p (not (= x y)))))
(get-qe (exists ((x U)) (not (= x a))))
(get-qe (exists ((x D) (y D)) (and p (distinct x y nil))))
; These can be simplified.
(get-qe (exists ((x U)) p))
(get-qe (exists ((x U)) (and (= x a) (P x))))
