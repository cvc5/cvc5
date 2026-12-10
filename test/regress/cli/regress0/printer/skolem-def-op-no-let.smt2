; REQUIRES: unrestricted-mode
; COMMAND-LINE: --print-skolem-definitions --parse-skolem-definitions
; EXPECT: (
; EXPECT: (and (> (@int_div_by_zero a) 0) (> (@int_div_by_zero b) 0))
; EXPECT: )
(set-option :produce-assertions true)
(set-logic QF_NIA)
(declare-fun b () Int)
(declare-fun a () Int)
(assert (and (> (@int_div_by_zero a) 0) (> (@int_div_by_zero b) 0)))
(get-assertions)
