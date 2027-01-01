; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: sat
; EXPECT: (error "Logic restricted in safe mode. Blocking models is not supported in safe mode.")
; EXIT: 1
(set-logic QF_UF)
(set-option :produce-models true)
(declare-const a Bool)
(declare-const b Bool)
(assert (or a b))
(check-sat)
(block-model-values (a b))
