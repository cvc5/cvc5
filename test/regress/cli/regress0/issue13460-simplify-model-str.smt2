; COMMAND-LINE: --produce-models
; EXPECT: sat
; EXPECT: false
; EXPECT: (((= (str.++ s "a") (str.++ t "a")) false))
(set-logic QF_S)
(declare-const s String)
(declare-const t String)
(assert (not (= s (str.++ "" t))))
(check-sat)
; should not impact the model
(simplify false)
(get-value ((= (str.++ s "a") (str.++ t "a"))))
