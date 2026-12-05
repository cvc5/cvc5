; COMMAND-LINE: --incremental --check-proofs --proof-check=eager
; COMMAND-LINE: --incremental --check-proofs --proof-check=eager --prop-proof-mode=sat-external-prove
; EXPECT: unsat
; EXPECT: unsat
(set-logic QF_UF)
(declare-fun x () Bool)
(declare-fun y () Bool)
(declare-fun z () Bool)
(assert (or x y z))
(assert (or y (not z)))
(assert (or z (not y)))
(assert (or (not y) (not z)))
(assert (or y (not x)))
(push 1)
(assert (or x y z z))
(check-sat)
(pop 1)
(check-sat)
