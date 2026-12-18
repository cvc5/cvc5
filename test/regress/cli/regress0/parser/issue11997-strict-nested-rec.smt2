; DISABLE-TESTER: dump
; REQUIRES: no-competition
; COMMAND-LINE: --strict-parsing
; SCRUBBER: grep -o "Datatype Foo has nested recursion, which is not allowed in strict parsing mode"
; EXPECT: Datatype Foo has nested recursion, which is not allowed in strict parsing mode
; EXIT: 1
(set-logic ALL)
(declare-datatype Foo ((Baz) (Bar (x Foo)) (Barr (y (Array Foo Int)))))
