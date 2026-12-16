; Ensures that evaluating membership in a non-rewritten re.loop does not
; crash during proof reconstruction.
; EXPECT: unsat
(set-logic QF_S)
(assert (not (= (and (str.in_re "b" ((_ re.loop 2 2) re.allchar)) false) false)))
(check-sat)
