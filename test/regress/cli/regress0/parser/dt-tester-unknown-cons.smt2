; DISABLE-TESTER: dump
; REQUIRES: no-competition
; SCRUBBER: grep -o "no constructor c for datatype D exists"
; EXPECT: no constructor c for datatype D exists
; EXIT: 1
(set-logic QF_DT)
(declare-datatype D ((a) (b)))
(declare-datatype E ((c) (d)))
(declare-const x D)
(assert ((_ is c) x))
(check-sat)
