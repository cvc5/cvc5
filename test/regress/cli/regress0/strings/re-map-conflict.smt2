; REQUIRES: no-safe-mode
; COMMAND-LINE: --strings-re-map-conflict --check-proofs --proof-granularity=dsl-rewrite --check-proofs-complete --no-proof-allow-trust
; EXPECT: unsat
(set-logic QF_S)
(declare-const x String)
; Counts alone do not suffice: the two images of "abc" are anagrams.
; Every matching prefix leaves a nonempty run of zeros on the left.
(assert (str.in_re x (re.+ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c")))))
(assert (= (str.replace_all (str.replace_all (str.replace_all x "a" "01") "b" "00") "c" "10")
           (str.replace_all (str.replace_all (str.replace_all x "a" "100") "b" "0") "c" "01")))
(check-sat)
