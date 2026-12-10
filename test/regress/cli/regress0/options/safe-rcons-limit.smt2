; limits on the reconstruction of rewrite proofs are expert options
; REQUIRES: safe-mode
; REQUIRES: no-competition
; DISABLE-TESTER: dump
; COMMAND-LINE: --proof-rewrite-rcons-step-limit=0
; EXPECT-ERROR: (error "Fatal error in option parsing: expert option proof-rewrite-rcons-step-limit cannot be set in safe mode.")
; EXIT: 1
(set-logic QF_LIA)
(declare-const x Int)
(assert (> x x))
(check-sat)
