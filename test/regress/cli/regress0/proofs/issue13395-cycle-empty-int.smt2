; COMMAND-LINE: --incremental --safe-mode=safe --check-proofs
; EXPECT: unsat
(set-logic ALL)
(declare-const n Int)
(push 1)
(assert (str.< (str.++ (str.from_int n) (str.from_int n)) (str.from_int n)))
(check-sat)
