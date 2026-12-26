; COMMAND-LINE: --check-proofs --proof-check=eager
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x (Seq Int))
(assert (not (=
  (seq.indexof (seq.++ (seq.unit 1) (seq.unit 2) x (seq.unit 3)) (seq.unit 3) 0)
  (+ 2 (seq.indexof (seq.++ x (seq.unit 3)) (seq.unit 3) 0)))))
(check-sat)
