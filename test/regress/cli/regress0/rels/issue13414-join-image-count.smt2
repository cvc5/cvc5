; REQUIRES: unrestricted-mode
; COMMAND-LINE: --sets-exp
; DISABLE-TESTER: dump
; SCRUBBER: grep -o "JoinImage cardinality constraint must be a constant"
; EXPECT: JoinImage cardinality constraint must be a constant
; EXIT: 1
(set-logic ALL)
(declare-const k Int)
(declare-const S (Set (Tuple Int)))
(assert (set.member (tuple 1) S))
(assert (not (set.member (tuple 1) (rel.join_image (as set.empty (Relation Int Int)) k))))
(check-sat)
