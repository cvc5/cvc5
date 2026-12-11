; REQUIRES: unrestricted-mode
; COMMAND-LINE: --miniscope-quant=agg --no-cegqi-midpoint
; EXPECT: sat
(set-logic NRA)
(declare-fun V () Real)
(assert (> V 0.0))
(assert
  (forall ((S Real) (S2 Real))
    (or (= S 0.0)
        (< S2 0.0)
        (<= S2 S)
        (> (* S2 V) (* S V)))))
(check-sat)
