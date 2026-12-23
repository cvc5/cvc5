; REQUIRES: unrestricted-mode
; COMMAND-LINE: --seq-array=eager
; EXPECT: sat
(set-logic ALL)
(declare-const s (Seq Int))
(define-fun empty () (Seq Int) (as seq.empty (Seq Int)))
(assert (= (seq.len s) 1))
(assert (distinct (seq.update (seq.update s 0 (seq.unit 44)) 0 empty)
                  (seq.update s 0 empty)))
(check-sat)
