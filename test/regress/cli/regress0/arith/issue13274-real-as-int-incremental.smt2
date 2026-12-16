; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: sat
(set-logic ALL)
(set-option :solve-real-as-int true)
(declare-const f0 Bool)
(declare-const f1 Real)
(assert (=> f0 (= 0 f1)))
(check-sat)
(assert (= 0 f1))
(check-sat)
