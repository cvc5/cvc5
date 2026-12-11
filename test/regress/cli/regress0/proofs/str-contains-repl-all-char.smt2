; DISABLE-TESTER: alethe
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-fun x () String)
(declare-fun y () String)
(assert (or
  (not (= (str.contains (str.replace_all x "A" y) "A") (and (str.contains x "A") (str.contains y "A"))))
  (str.suffixof "A" (str.replace_all x "A" "B"))
))
(check-sat)
