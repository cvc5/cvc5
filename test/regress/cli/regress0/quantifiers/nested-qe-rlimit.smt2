; COMMAND-LINE: --incremental --rlimit-per=1
; Nested quantifier elimination fails since it runs out of resources. In this
; case, each get-qe should return its argument. Previously, the nested
; quantified formulas, or the argument, were replaced by their negation.
; EXPECT: (exists ((x Int)) (forall ((y Int)) (or (P y) (not (>= (+ x (* (- 1) y)) 0)))))
; EXPECT: (forall ((x Int)) (not (forall ((y Int)) (or (not (P y)) (>= (+ x (* (- 1) y)) 0)))))
; EXPECT: (exists ((x Int)) (forall ((y Int)) (or (not (>= (+ x (* (- 1) y)) 0)) (not (forall ((z Int)) (or (not (P z)) (>= (+ y (* (- 1) z)) 0)))))))
; EXPECT: (forall ((x Int)) (not (forall ((y Int)) (or (>= (+ x (* (- 1) y)) 0) (not (forall ((z Int)) (or (P z) (>= (+ y (* (- 1) z)) 1))))))))
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(get-qe (exists ((x Int)) (forall ((y Int)) (or (P y) (> y x)))))
(get-qe (forall ((x Int)) (exists ((y Int)) (and (P y) (> y x)))))
(get-qe (exists ((x Int)) (forall ((y Int)) (or (> y x) (exists ((z Int)) (and (P z) (> z y)))))))
(get-qe (forall ((x Int)) (exists ((y Int)) (and (> y x) (forall ((z Int)) (or (P z) (< z y)))))))
