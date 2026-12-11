; COMMAND-LINE: --miniscope-quant=off
; EXPECT: unsat
; Inequality variable elimination keeps a variable-free disjunct.
(set-logic LIA)
(declare-const c Bool)
(assert (forall ((y Int)) (or (>= 0 y) c)))
(assert (not c))
(check-sat)
