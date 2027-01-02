; DISABLE-TESTER: dump
; REQUIRES: no-competition
; SCRUBBER: grep -o "expecting a bit-vector term"
; EXPECT: expecting a bit-vector term
; EXIT: 1
(set-logic QF_BV)
(declare-const c (_ BitVec 1))
(assert (bvite c true false))
(check-sat)
