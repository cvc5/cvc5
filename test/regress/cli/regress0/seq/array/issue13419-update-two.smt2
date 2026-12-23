; REQUIRES: unrestricted-mode
; COMMAND-LINE: --seq-array=eager
; EXPECT: sat
(set-logic ALL)
(declare-const s (Seq Int))
(assert (= (seq.len s) 3))
(assert (= (seq.nth s 1) 0))
(assert (= (seq.nth (seq.update s 0 (seq.++ (seq.unit 7) (seq.unit 8))) 1) 8))
(check-sat)
