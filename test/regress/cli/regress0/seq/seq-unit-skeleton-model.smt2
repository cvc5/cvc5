; COMMAND-LINE: --check-models
; EXPECT: sat
; The equivalence class of (seq.unit x0) is assigned the non-constant skeleton
; (seq.unit x0) during model construction. It must be marked as the skeleton
; for that class, otherwise its value may be computed from another term of the
; class (here the inner seq.replace), which led to a model with x0 = 0 that
; violates the assertion.
(set-logic ALL)
(declare-fun q0 () (Seq Int))
(declare-fun x0 () Int)
(assert (seq.suffixof (seq.replace q0 (seq.replace (seq.unit x0) (seq.unit 0) q0) (seq.unit x0)) q0))
(check-sat)
