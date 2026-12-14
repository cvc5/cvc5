; set.complement requires --sets-exp, also when it is eliminated by rewriting
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: (error "Logic restricted in safe mode. Cannot handle assertion with term of kind set.complement in this configuration.")
; EXIT: 1
(set-logic QF_UFLIAFS)
(declare-const s (Set Int))
(declare-const x Int)
(assert (set.member x s))
(assert (set.member x (set.complement s)))
(check-sat)
