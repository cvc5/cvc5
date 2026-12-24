; COMMAND-LINE: --incremental
; EXPECT: false
; EXPECT: false
;; Both (= (+ 1 c3) (+ 1 c4)) and (= c3 c4) are atoms of the first query, which
;; correspond to the same constraint in the linear solver. The second query has
;; only the latter, and must not propagate the former.
(set-logic LIA)
(declare-const c1 Int)
(declare-const c2 Int)
(declare-const c3 Int)
(declare-const c4 Int)
(declare-const c5 Int)
(get-qe (forall ((x Int) (p Bool) (y Int) (q Bool) (r Bool)) (or (= (+ c4 (* (- 1) c5)) (- (ite p (+ y 1) y) x)) (= (+ 1 c3 (* c5 (- 1))) (- (ite p (+ y 1) y) x)) (= (+ (- (ite p (+ y 1) y) x) (ite q (+ c4 1) c4) (* (- 1) (ite r (+ c3 1) c3))) (- (ite p (+ y 1) y) x)))))
(get-qe (forall ((x Int) (p Bool) (y Int) (q Bool)) (or (= c2 (- x (ite p y (+ y 1)))) (= (- x (ite p y 0)) (+ 1 c5 (* c4 (- 1)))) (> (- x (ite p y c1)) (+ 1 c5 (* c3 (- 1)))))))
