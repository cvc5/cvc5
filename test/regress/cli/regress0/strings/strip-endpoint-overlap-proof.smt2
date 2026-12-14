; Requires stripping a proper prefix (resp. suffix) of a constant that overlaps
; with the second argument, e.g. "a" from "aa" in the first disjunct.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(assert (or
  (not (= (str.contains (str.++ "aa" x) "ab") (str.contains (str.++ "a" x) "ab")))
  (not (= (str.contains (str.++ x "bb") "ab") (str.contains (str.++ x "b") "ab")))
  (not (= (str.replace (str.++ "aa" x) "ab" "") (str.++ "a" (str.replace (str.++ "a" x) "ab" ""))))))
(check-sat)
