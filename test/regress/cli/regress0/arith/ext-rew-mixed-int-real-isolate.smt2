; REQUIRES: unrestricted-mode
; COMMAND-LINE: --ext-rew-prep=agg
; EXPECT: unsat
; Since r - s is not an integer, the first assertion implies (not b). We
; previously answered sat, since the extended rewriter solved the equality for
; the ite term by rounding (- r s) to an integer.
(set-logic ALL)
(declare-const b Bool)
(declare-const i Int)
(declare-const r Real)
(declare-const s Real)
(assert (= r (+ s (to_real (ite b (to_int (- r s)) i)))))
(assert b)
(assert (< s r (+ s 1.0)))
(check-sat)
