; Ethos does not support mixed integer and real arithmetic in reference files.
; DISABLE-TESTER: cpc-reference
; COMMAND-LINE: --preregister-mode=lazy
; EXPECT: unsat
; DISABLE-TESTER: alethe
; Theory rewrite of a to_int lemma atom whose rewritten form is not in normal form.
(set-logic ALL)
(declare-const u Int)
(define-fun w () Int (mod (to_int (ite (is_int (/ u 3.5)) 1.0 0.0)) 256))
(assert (= 0 (to_int (+ 0.49 (* u w) 1))))
(check-sat)
