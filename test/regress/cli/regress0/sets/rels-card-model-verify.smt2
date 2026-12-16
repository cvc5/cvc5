; REQUIRES: unrestricted-mode
; COMMAND-LINE: --model-verify --produce-models
; EXPECT: sat
; The sets solver is incomplete for the cardinality of relations. No theory
; needs a model during solving, so the candidate model must be built before
; it is verified.
(set-logic QF_ALL)
(declare-const R (Relation Int Int))
(assert (set.member (tuple 1 2) R))
(assert (= (set.card (rel.transpose R)) 1))
(check-sat)
