; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --bool-to-bv=all
; EXPECT-ERROR: (error "Fatal error in option parsing: cannot set option bool-to-bv in safe mode, as this option does not support proofs")
; EXIT: 1
(set-logic QF_BV)
(declare-const a (_ BitVec 1))
(declare-const b (_ BitVec 1))
(assert (= (bvand a b) #b1))
(check-sat)
