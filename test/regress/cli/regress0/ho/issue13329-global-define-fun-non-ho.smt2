; REQUIRES: no-competition
; REQUIRES: unrestricted-mode
; EXIT: 1
; SCRUBBER: grep -o "Function terms are only supported with higher-order logic"
; EXPECT: Function terms are only supported with higher-order logic
(set-logic ALL)
(set-option :global-declarations true)
(declare-const S (Set Int))
(define-fun f ((x Int)) Int (+ x 1))
(define-fun g ((y Int)) (Set Int) (set.map f (set.insert y S)))
(check-sat)
