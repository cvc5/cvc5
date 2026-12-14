; COMMAND-LINE: --miniscope-quant=conj
; EXPECT: unsat
; Inequality variable elimination of a nested quantifier keeps a disjunct.
(set-logic LRA)
(declare-const x Real)
(declare-const b Bool)
(assert (forall ((z Real)) (and (forall ((y Real)) (or (= z x) (< (+ y z) 25))) b)))
(check-sat)
