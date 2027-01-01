; REQUIRES: no-safe-mode
; COMMAND-LINE: --strings-re-map-conflict --incremental --produce-unsat-cores --check-unsat-cores --check-proofs --proof-check=lazy --proof-granularity=dsl-rewrite --proof-pedantic=10 --check-proofs-complete --no-proof-allow-trust
; EXPECT: unsat
; EXPECT: sat
; EXPECT: unsat
; EXPECT: sat
; An empty input makes all intermediate outputs equal. A later check
; must still compare the two complete maps. Only the nonempty
; membership can justify refuting their equality.
(set-logic QF_S)
(declare-const w String)
(define-fun r () RegLan (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c")))
(define-fun l () String (str.replace_all (str.replace_all (str.replace_all w "a" "1111") "b" "1110") "c" "1"))
(define-fun h () String (str.replace_all (str.replace_all (str.replace_all w "a" "110") "b" "1") "c" "1111"))
(declare-const irrelevant String)
(assert (! (= irrelevant "not in the core") :named unused))
(assert (! (= l h) :named same))
(push 1)
(assert (! (str.in_re w (re.+ r)) :named blocks))
(check-sat)
(pop 1)
(check-sat-assuming ((= w "")))
(check-sat-assuming ((str.in_re w (re.+ r))))
(check-sat-assuming ((str.in_re w (re.* r))))
