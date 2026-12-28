; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(set-info :status unsat)
(declare-const a (Array RoundingMode Bool))
(declare-const r RoundingMode)
(assert (select a r))
(assert (not (select a RNE)))
(assert (not (select a RNA)))
(assert (not (select a RTP)))
(assert (not (select a RTN)))
(assert (not (select a RTZ)))
(check-sat)
