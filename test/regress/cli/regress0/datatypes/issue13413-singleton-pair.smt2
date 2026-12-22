; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(declare-codatatypes ((S 0)) (((c (next S)))))
(declare-datatypes ((P 0)) (((mkp (fst S) (snd S)))))
(declare-const p P)
(declare-const q P)
(assert (not (= p q)))
(check-sat)
