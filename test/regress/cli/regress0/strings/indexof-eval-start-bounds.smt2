; EXPECT: unsat
; The evaluator must not take the start position of str.indexof modulo 2^32.
; Otherwise it evaluates (str.indexof "B" "B" 4294967296) to 0 instead of -1,
; and the proof needs a trust step where it could use the rule evaluate. The
; other terms check the start position at and past the length of the string.
(set-logic QF_SLIA)
(assert (or
  (not (= (str.indexof "AB" "" 2) 2))
  (not (= (str.indexof "AB" "B" 2) (- 1)))
  (not (= (str.indexof "AB" "" 3) (- 1)))
  (not (= (str.indexof "B" "B" 4294967296) (- 1)))
  (not (= (str.indexof "AB" "" 4294967296) (- 1)))
  (not (= (str.indexof "AB" "B" 4294967297) (- 1)))))
(check-sat)
