; REQUIRES: unrestricted-mode
; COMMAND-LINE: --model-verify --produce-models
; EXPECT: unknown
; The candidate model for S cannot be constructed, since its cardinality is
; too large. This must not be an error, since the model was not requested.
(set-logic QF_ALL)
(declare-const R (Relation Int Int))
(declare-const S (Set Int))
(assert (set.member (tuple 1 2) R))
(assert (= (set.card (rel.transpose R)) 1))
(assert (= (set.card S) 4294967296))
(check-sat)
