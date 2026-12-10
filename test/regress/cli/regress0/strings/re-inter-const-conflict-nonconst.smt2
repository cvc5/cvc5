; Proof of re.inter constant elimination to re.none, where the intersection
; also contains a non-constant regular expression.
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.in_re x (re.inter (str.to_re "b") (str.to_re y) (re.range "c" "d"))))
(check-sat)
