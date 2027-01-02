; DISABLE-TESTER: dump
; REQUIRES: no-competition
; SCRUBBER: grep -o "expecting arithmetic terms to POW"
; EXPECT: expecting arithmetic terms to POW
; EXIT: 1
(set-logic ALL)
(simplify (^ true false))
