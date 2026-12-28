; REQUIRES: unrestricted-mode
; DISABLE-TESTER: dump
; SCRUBBER: grep -o '(error "Parse Error:'
; EXPECT: (error "Parse Error:
; EXIT: 1
(set-logic ALL)
(declare-const A (Bag UnitTuple))
(declare-const B (Table Int))
; product requires non-nullary tables
(assert (= (bag.count (tuple 5) (table.product A B)) 3))
(check-sat)
