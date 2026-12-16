; tuple.project is only supported by the expert proof signature
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: (error "Logic restricted in safe mode. Cannot handle assertion with term of kind tuple.project in this configuration.")
; EXIT: 1
(set-logic QF_DT)
(declare-const t (Tuple Bool Bool))
(assert (not (= ((_ tuple.project 1 0) t) (tuple ((_ tuple.select 1) t) ((_ tuple.select 0) t)))))
(check-sat)
