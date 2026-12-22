; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic QF_DT)
(declare-codatatypes ((Str 1)) ((par (T) ((cons (hd T) (tl (Str T)))))))
(declare-const x (Str Bool))
(declare-const y (Str Bool))
(assert (= (tl x) x))
(assert (= (tl y) y))
(assert (= (hd x) (hd y)))
(assert (distinct x y))
(check-sat)
