; COMMAND-LINE: --incremental
; With incremental solving, each answer is the one of a fresh solver for the
; same assertions.
; EXPECT: (not (>= a 9))
; EXPECT: sat
; EXPECT: (not (>= a 9))
; EXPECT: (>= a 9)
; EXPECT: false
; EXPECT: true
; EXPECT: (not (>= a 9))
; EXPECT: (>= a 9)
; EXPECT: sat
; EXPECT: true
; EXPECT: false
; EXPECT: sat
(set-logic LIA)
(declare-fun a () Int)
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
(check-sat-assuming ((< a 0)))
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
(get-qe (exists ((y Int)) (and (> y 7) (< y a))))
(get-qe (exists ((x Int)) (> x x)))
(get-qe (exists ((x Int)) (= x x)))
(get-qe-disjunct (exists ((x Int)) (and (> x a) (< x 10))))
(get-qe-disjunct (exists ((y Int)) (and (> y 7) (< y a))))
(assert (< a 0))
(check-sat)
(get-qe (exists ((x Int)) (and (> x a) (< x 10))))
(get-qe (exists ((y Int)) (and (> y 7) (< y a))))
(check-sat)
