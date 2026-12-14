; REQUIRES: unrestricted-mode
; COMMAND-LINE: --miniscope-quant=agg --no-cegqi-midpoint --cegqi-min-bounds
; EXPECT: sat
; --cegqi-min-bounds avoids a random choice between lower and upper bounds in
; cegqi, without which some variants of this benchmark do not terminate.
(set-logic NRA)
(assert
  (forall ((S Real) (S2 Real))
    (or (<= S 0.0)
        (< S2 0.0)
        (<= S2 S)
        (< (* S S) (* S2 S2)))))
(check-sat)
