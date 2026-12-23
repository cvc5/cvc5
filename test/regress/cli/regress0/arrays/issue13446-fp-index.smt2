; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(set-info :status unsat)
(declare-const a (Array Float32 Bool))
(declare-const x Float32)
(assert (fp.leq x (_ +zero 8 24)))
(assert (fp.geq x (_ +zero 8 24)))
(assert (select a x))
(assert (not (select a (_ +zero 8 24))))
(assert (not (select a (_ -zero 8 24))))
(check-sat)
