; Model values after get-timeout-core-assuming must account for the symbols
; that preprocessing solved by top-level substitutions, including defined
; symbols.
; EXPECT: sat
; EXPECT: ((a true) ((= x (+ y 1)) true) ((= y (* 2 z)) true) ((> z 5) true) ((> f 12) true) (p true))
(set-logic QF_LIA)
(set-option :produce-models true)
(set-option :produce-unsat-cores true)
(declare-const a Bool)
(declare-const p Bool)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(define-fun f () Int (+ y 1))
(assert a)
(assert (= x (+ y 1)))
(assert (= y (* 2 z)))
(assert (> z 5))
(get-timeout-core-assuming (p))
(get-value (a (= x (+ y 1)) (= y (* 2 z)) (> z 5) (> f 12) p))
