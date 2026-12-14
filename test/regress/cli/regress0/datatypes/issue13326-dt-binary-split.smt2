; REQUIRES: unrestricted-mode
; COMMAND-LINE: --dt-binary-split
; EXPECT: unsat
(set-logic QF_DT)
(declare-datatype Unit ((u0) (u1)))
(declare-const p0 Unit)
(declare-const p1 Unit)
(declare-const p2 Unit)
(assert (distinct p0 p1))
(assert (distinct p0 p2))
(assert (distinct p1 p2))
(check-sat)
