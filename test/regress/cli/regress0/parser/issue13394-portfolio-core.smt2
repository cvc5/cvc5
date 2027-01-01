; REQUIRES: unrestricted-mode
; REQUIRES: portfolio
; COMMAND-LINE: --use-portfolio
; The portfolio driver cannot replay a parse-only benchmark dump.
; DISABLE-TESTER: dump
; EXPECT: unsat
; EXPECT: (
; EXPECT: current
; EXPECT: )
(set-option :produce-unsat-cores true)
(set-option :global-declarations true)
(set-logic QF_LIA)
(assert (! false :named old))
(reset-assertions)
(assert (! false :named current))
(check-sat)
(get-unsat-core)
