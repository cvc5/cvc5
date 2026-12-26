; COMMAND-LINE: --produce-models
; EXPECT: sat
; EXPECT: false
; EXPECT: (((or (> x 0) (< x 0)) true))
(set-logic QF_LIA)
(declare-const x Int)
(assert (or (> x 0) (< x 0)))
(check-sat)
; should not impact the model
(simplify false)
(get-value ((or (> x 0) (< x 0))))
