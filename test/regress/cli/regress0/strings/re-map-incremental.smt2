; REQUIRES: no-safe-mode
; COMMAND-LINE: --strings-re-map-conflict --incremental
; EXPECT: unsat
; EXPECT: sat
; EXPECT: sat
(set-logic QF_SLIA)
(declare-const x String)
(define-fun r () RegLan (re.union (str.to_re "a") (str.to_re "b")))
(push 1)
(assert (= (str.replace_all x "a" "aa") (str.replace_all x "b" "bb")))
(check-sat-assuming ((str.in_re x (re.+ r))))
; The empty input is now possible.
(check-sat-assuming ((str.in_re x (re.* r))))
(pop 1)
; Neither first block matches, but "ab" produces "010" on both sides.
(assert (str.in_re x (re.+ r)))
(assert (= (str.len x) 2))
(assert (= (str.replace_all (str.replace_all x "a" "0") "b" "10")
           (str.replace_all (str.replace_all x "a" "01") "b" "0")))
(check-sat)
