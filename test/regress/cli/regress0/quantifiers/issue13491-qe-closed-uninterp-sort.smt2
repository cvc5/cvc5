; COMMAND-LINE: --incremental
; EXPECT: (forall ((x U) (y U)) (= x y))
; EXPECT: (exists ((x U) (y U)) (not (= x y)))
; EXPECT: (exists ((x U) (y U)) (not (= x y)))
; EXPECT: (exists ((x (V Int)) (y (V Int))) (not (= x y)))
; EXPECT: (exists ((x (L U)) (y (L U))) (not (= x y)))
; EXPECT: (exists ((x D) (y D) (z D)) (and (not (= x y)) (not (= x z)) (not (= y z))))
; EXPECT: true
; EXPECT: true
; EXPECT: true
(set-logic ALL)
(declare-sort U 0)
(declare-sort V 1)
(declare-datatypes ((L 1)) ((par (T) ((cons (hd T) (tl (L T))) (lnil)))))
(declare-datatype D ((mk (sel U)) (nil)))
; The truth value of these depends on the interpretation of U or V.
(get-qe (forall ((x U) (y U)) (= x y)))
(get-qe (exists ((x U) (y U)) (distinct x y)))
(get-qe-disjunct (exists ((x U) (y U)) (distinct x y)))
(get-qe (exists ((x (V Int)) (y (V Int))) (distinct x y)))
(get-qe (exists ((x (L U)) (y (L U))) (distinct x y)))
(get-qe (exists ((x D) (y D) (z D)) (distinct x y z)))
; The truth value of these does not.
(get-qe (exists ((x (L Int)) (y (L Int))) (distinct x y)))
(get-qe (exists ((x U) (y U)) (= x y)))
(get-qe (exists ((x U)) true))
