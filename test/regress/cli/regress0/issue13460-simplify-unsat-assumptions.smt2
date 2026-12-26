; COMMAND-LINE: --incremental --produce-unsat-assumptions
; EXPECT: unsat
; EXPECT: 2
; EXPECT: (p)
(set-logic QF_LIA)
(declare-const x Int)
(declare-const p Bool)
(assert (=> p (> x 0)))
(assert (< x 0))
(check-sat-assuming (p))
; should not impact the unsat assumptions
(simplify (+ 1 1))
(get-unsat-assumptions)
