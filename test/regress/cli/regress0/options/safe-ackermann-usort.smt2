; eager bit-blasting replaces uninterpreted sorts by bit-vectors, which has no proof support
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --bitblast=eager
; EXPECT: (error "Logic restricted in safe mode. Ackermannization of uninterpreted sorts to bit-vectors (e.g. as enabled by eager bit-blasting) is not supported in safe mode.")
; EXIT: 1
(set-logic QF_UFBV)
(declare-sort A 0)
(declare-const x A)
(declare-const y A)
(declare-const z A)
(assert (distinct x y z))
(assert (= x y))
(check-sat)
