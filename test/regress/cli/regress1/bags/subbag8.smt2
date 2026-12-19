; REQUIRES: unrestricted-mode
; COMMAND-LINE: --check-proofs --proof-granularity=theory-rewrite
; COMMAND-LINE: --check-proofs --proof-granularity=dsl-rewrite
; EXPECT: unsat
; The proof needs the lemma for a false subbag at both granularities.
(set-logic ALL)
(declare-fun B () (Bag Int))
(declare-fun x () Int)
(assert (>= (bag.count x B) 2))
(assert (not (bag.subbag (bag x 2) B)))
(check-sat)
