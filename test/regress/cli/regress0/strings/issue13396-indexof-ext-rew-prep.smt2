; REQUIRES: unrestricted-mode
; COMMAND-LINE: --ext-rew-prep=use
; EXPECT: sat
(set-logic ALL)
(declare-const x Int)
(declare-const t String)
(assert (= 0 (str.indexof t t (* x x))))
(check-sat)
