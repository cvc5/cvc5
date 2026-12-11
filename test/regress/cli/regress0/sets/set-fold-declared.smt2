; REQUIRES: unrestricted-mode
; SCRUBBER: grep -o "must be a lambda"
; EXPECT: must be a lambda
; EXIT: 1
; A declared function can be any function, so it may depend on the order of
; the elements, which set.fold leaves unspecified.
(set-logic HO_ALL)
(declare-fun f (Int Int) Int)
(declare-const A (Set Int))
(assert (= (set.fold f 0 A) 1))
(check-sat)
