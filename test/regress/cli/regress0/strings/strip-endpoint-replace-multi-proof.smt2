; Requires stripping a prefix of two or more characters of a constant from the
; first argument of str.replace, where the prefix overlaps with the second
; argument when considered in isolation.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(assert (or
  (not (= (str.replace (str.++ "aaa" x) "ab" "") (str.++ "aa" (str.replace (str.++ "a" x) "ab" ""))))
  (not (= (str.replace (str.++ "aaaa" x) "ab" "") (str.++ "aaa" (str.replace (str.++ "a" x) "ab" ""))))))
(check-sat)
