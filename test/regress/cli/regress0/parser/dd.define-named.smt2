; Ethos does not support using names introduced by :named in reference files.
; DISABLE-TESTER: cpc-reference
; EXPECT: unsat
(set-logic ALL)
(set-option :global-declarations true)
(assert (! false :named x!1))
(assert x!1)
(check-sat)
