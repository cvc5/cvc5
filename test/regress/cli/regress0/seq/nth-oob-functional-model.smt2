; COMMAND-LINE: --produce-models --dag-thresh=0
; EXPECT: sat
; EXPECT: (((or (not (= x (seq.unit 0))) (= (seq.nth x 5) (seq.nth (seq.unit 0) 5))) true))
; seq.nth is uninterpreted out of bounds, but it is still a function: if x has
; the value (seq.unit 0) in the model, then (seq.nth x 5) and
; (seq.nth (seq.unit 0) 5) must have the same value.
(set-logic QF_SLIA)
(declare-const a Int)
(declare-const x (Seq Int))
(assert (= x (seq.unit a)))
(assert (not (= (seq.nth x 5) (seq.nth (seq.unit 0) 5))))
(check-sat)
(get-value ((or (not (= x (seq.unit 0))) (= (seq.nth x 5) (seq.nth (seq.unit 0) 5)))))
