; DISABLE-TESTER: dump
; REQUIRES: no-competition
; SCRUBBER: grep -o "Expected argument of tester to have datatype sort, got Int"
; EXPECT: Expected argument of tester to have datatype sort, got Int
; EXIT: 1
(set-logic ALL)
(declare-datatype D ((a) (b)))
(assert ((_ is a) 3))
(check-sat)
