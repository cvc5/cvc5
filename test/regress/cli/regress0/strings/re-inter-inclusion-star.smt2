; EXPECT: unsat
; Regression for the RE_INTER_INCLUSION rewrite when R2 includes R1 because the
; star (re.* "ab") includes an intersection with itself. The proof must check
; in CPC, where $str_re_includes shows this inclusion.
(set-logic QF_S)
(declare-const s String)
(define-fun R1 () RegLan
  (re.++ (str.to_re "x")
         (re.inter (re.* (str.to_re "ab")) (re.++ (re.range "a" "c") (re.* (re.range "a" "c"))))
         (str.to_re "y")))
(define-fun R2 () RegLan
  (re.++ (str.to_re "x") (re.* (str.to_re "ab")) (str.to_re "y")))
(assert (str.in_re s R1))
(assert (not (str.in_re s R2)))
(check-sat)
