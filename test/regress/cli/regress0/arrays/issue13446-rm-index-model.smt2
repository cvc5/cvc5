; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(set-info :status sat)
(declare-const a (Array RoundingMode Bool))
(declare-const r RoundingMode)
(assert (select a r))
(assert (not (select a RTZ)))
(check-sat)
