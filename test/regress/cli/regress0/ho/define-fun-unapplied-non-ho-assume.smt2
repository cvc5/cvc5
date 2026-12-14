; REQUIRES: no-competition
; REQUIRES: unrestricted-mode
; EXIT: 1
; SCRUBBER: grep -o "Function terms are only supported with higher-order logic"
; EXPECT: Function terms are only supported with higher-order logic
(set-logic ALL)
(set-option :incremental true)
(declare-const S (Set Int))
(declare-const T (Set Int))
(define-fun f ((x Int)) Int (+ x 1))
(assert (= S (set.singleton 0)))
(check-sat-assuming ((= T S)))
(check-sat-assuming ((= (set.map f S) T)))
