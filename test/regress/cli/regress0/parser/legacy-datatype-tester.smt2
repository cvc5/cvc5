; Ethos does not support legacy datatype testers in reference files.
; DISABLE-TESTER: cpc-reference
; COMMAND-LINE:
; COMMAND-LINE: --no-strict-parsing
; EXPECT: unsat
(set-logic QF_DT)
(declare-datatype T ((C) (D)))
(assert (is-C D))
(check-sat)
