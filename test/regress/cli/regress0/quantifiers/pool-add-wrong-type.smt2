; DISABLE-TESTER: dump
; REQUIRES: no-competition
; EXPECT: (error "Parse Error: pool-add-wrong-type.smt2:9.64: Expecting the term of an add-to-pool annotation to have the element type of the pool.")
; EXIT: 1
(set-logic ALL)
(declare-fun P (Int) Bool)
(declare-const S (Set Bool))
; the term (+ x 1) of the annotation is not of the element type of S
(assert (forall ((x Int)) (! (P x) :inst-add-to-pool ((+ x 1) S))))
(check-sat)
