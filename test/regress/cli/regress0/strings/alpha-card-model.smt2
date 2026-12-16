; COMMAND-LINE: --strings-alpha-card=128
; EXPECT: sat
; EXPECT: (((and (< (str.to_code x) 128) (< (str.to_code y) 128) (< (str.to_code z) 128)) true))
(set-logic QF_SLIA)
(set-option :produce-models true)
(declare-fun x () String)
(declare-fun y () String)
(declare-fun z () String)
(assert (distinct x y z))
(assert (= (str.len x) 1))
(assert (= (str.len y) 1))
(assert (= (str.len z) 1))
; The three distinct characters must occupy the last three code points.
(assert (>= (str.to_code x) 125))
(assert (>= (str.to_code y) 125))
(assert (>= (str.to_code z) 125))
(check-sat)
(get-value ((and (< (str.to_code x) 128) (< (str.to_code y) 128) (< (str.to_code z) 128))))
