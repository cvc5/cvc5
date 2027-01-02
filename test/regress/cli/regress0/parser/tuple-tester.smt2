; EXPECT: (error "Parse Error: tuple-tester.smt2:8.24: Bad syntax for (_ is X), X cannot be a tuple constructor.")
; EXIT: 1
; DISABLE-TESTER: dump
; REQUIRES: no-competition
;; Testers of tuples are not supported.
(set-logic ALL)
(declare-const u (Tuple Int))
(assert ((_ is tuple) u))
(check-sat)
