; DISABLE-TESTER: dump
; REQUIRES: unrestricted-mode
; COMMAND-LINE: --produce-abducts
; SCRUBBER: grep -o "Cannot enumerate values of non-well-founded datatype"
; EXPECT: Cannot enumerate values of non-well-founded datatype
; EXIT: 1
(set-logic ALL)
(declare-fun x () Int)
(get-abduct A (> x 0) ((B Bool)) ((B Bool ((not B)))))
