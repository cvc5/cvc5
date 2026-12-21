; DISABLE-TESTER: dump
; SCRUBBER: grep -o '(error "Parse Error:'
; EXPECT: (error "Parse Error:
; EXIT: 1
(set-logic ALL)
(declare-const A (Set UnitTuple))
(declare-const B (Relation Int))
; product requires non-nullary relations
(assert (set.member (tuple 5) (rel.product A B)))
(check-sat)
