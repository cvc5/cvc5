; Proof reconstruction of MACRO_QUANT_MINISCOPE must not apply to an ITE whose
; condition has bound variables (previously crashed in proof post-processing).
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun q (U) Bool)
(declare-const d Bool)
(declare-const e Bool)
(declare-const u U)
(assert (forall ((y U) (x U)) (! (ite (q x) d e) :qid q)))
(assert (not (ite (q u) d e)))
(check-sat)
