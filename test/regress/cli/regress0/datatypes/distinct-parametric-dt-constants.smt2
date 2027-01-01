; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: sat
; A parametric datatype constructor application without type ascription and
; the same application with ascription denote the same value, so distinct
; must not be rewritten to true before the arguments are normalized.
(set-logic ALL)
(set-option :incremental true)
(declare-datatypes ((Option 1)) ((par (X) ((none) (some (val X))))))
(declare-datatypes ((Pair 2)) ((par (X Y) ((pair (fst X) (snd Y))))))
(push 1)
(assert (distinct (some true) ((as some (Option Bool)) true)))
(check-sat)
(pop 1)
(push 1)
(assert (distinct (pair 1 true) ((as pair (Pair Int Bool)) 1 true)))
(check-sat)
(pop 1)
(push 1)
(assert (distinct (some (some 1)) ((as some (Option (Option Int))) ((as some (Option Int)) 1))))
(check-sat)
(pop 1)
(push 1)
(assert (distinct (set.singleton (some true)) (set.singleton ((as some (Option Bool)) true))))
(check-sat)
(pop 1)
(push 1)
(assert (distinct (some true) ((as some (Option Bool)) false)))
(check-sat)
(pop 1)
