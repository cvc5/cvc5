; REQUIRES: unrestricted-mode
; COMMAND-LINE: --finite-model-find --sort-inference --incremental
; EXPECT: unknown
; EXPECT: unsat
; Variant of sort-infer-nonmonotonic-orig.smt2 where the first check-sat is
; interrupted while adding instantiations. These must not be lost, otherwise
; the second call would answer sat.
(set-logic UFC)
(declare-sort U 0)
(declare-fun r (U) Bool)
(declare-fun f (U) U)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(assert (_ fmf.card U 2))
(assert (not (= a b)))
(assert (r a))
(assert (r b))
(assert (forall ((X U) (Y U)) (or (= X Y) (r X))))
(assert (forall ((X U)) (not (= (f X) c))))
(assert (forall ((X U) (Y U)) (=> (= (f X) (f Y)) (= X Y))))
(set-option :reproducible-resource-limit 310)
(check-sat)
(set-option :reproducible-resource-limit 0)
(check-sat)
