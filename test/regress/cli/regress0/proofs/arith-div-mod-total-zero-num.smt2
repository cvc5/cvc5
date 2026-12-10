; DISABLE-TESTER: alethe
; EXPECT: unsat
(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(assert (or (not (= (div 0 (+ (* x x) 1)) 0)) (not (= (mod 0 (+ (* y y) 1)) 0))))
(check-sat)
