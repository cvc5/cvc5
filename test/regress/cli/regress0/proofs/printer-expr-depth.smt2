; COMMAND-LINE: --expr-depth=1
; EXPECT: unsat
(set-logic QF_UF)
(declare-fun f (Bool) Bool)
(declare-const p Bool)
(assert (f (not p)))
(assert (not (f (not p))))
(check-sat)
