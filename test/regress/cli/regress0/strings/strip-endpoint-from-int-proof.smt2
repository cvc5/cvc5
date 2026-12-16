; Requires stripping (str.from_int n) from the end of the first argument of
; str.contains, where the second argument is not a constant.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const y String)
(declare-const w String)
(declare-const n Int)
(assert (str.contains (str.++ (str.substr w 1 1) (str.from_int n)) (str.++ "b" y "a")))
(check-sat)
