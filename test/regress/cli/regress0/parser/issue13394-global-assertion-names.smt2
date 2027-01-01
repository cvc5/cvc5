; COMMAND-LINE: --incremental
; EXPECT: unsat
; EXPECT: (
; EXPECT: afterPop
; EXPECT: )
; EXPECT: unsat
; EXPECT: (
; EXPECT: afterReset
; EXPECT: )
; EXPECT: unsat
; EXPECT: (
; EXPECT: )
(set-option :produce-unsat-cores true)
(set-option :global-declarations true)
(set-logic QF_UF)
(push 1)
(assert (! false :named old))
(pop 1)
(assert (! false :named afterPop))
(push 2)
(assert (! false :named nested))
(pop 2)
(check-sat)
(get-unsat-core)
(reset-assertions)
(assert (! false :named afterReset))
(check-sat)
(get-unsat-core)
(reset-assertions)
; The global alias still denotes false. This assertion has no label.
(assert old)
(check-sat)
(get-unsat-core)
