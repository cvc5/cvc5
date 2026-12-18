; REQUIRES: unrestricted-mode
; COMMAND-LINE: --dt-share-sel
; EXPECT: sat
(set-logic ALL)
(declare-datatypes ((D 0)) (((A (x Int) (y Int)) (B (z Int)))))
(declare-const v D)
(assert (= (x (B 5)) 6))
(assert ((_ is B) v))
(assert (not (= (x v) (z v))))
(check-sat)
