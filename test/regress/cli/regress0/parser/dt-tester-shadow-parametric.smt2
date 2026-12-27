; Ethos resolves the index of testers in the current scope in reference files.
; DISABLE-TESTER: cpc-reference
; EXPECT: unsat
(set-logic QF_UFDTLIA)
(declare-datatype O (par (T) ((none) (some (val T)))))
(declare-const x (O Int))
(assert (let ((none (as none (O Int)))) ((_ is none) x)))
(assert (let ((some x)) ((_ is some) some)))
(check-sat)
