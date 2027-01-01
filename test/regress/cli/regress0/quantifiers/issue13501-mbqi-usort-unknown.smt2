; COMMAND-LINE: --mbqi -i
; EXPECT: unknown
; EXPECT: unknown
; EXPECT: unknown
; We previously answered sat with models where U has more than one element.
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((D 0) (E 0)) (((C (s1 (Set U)))) ((F (f1 (Seq U))))))
(declare-const u U)
(assert (forall ((x U)) (= x u)))

; values of U in sets, this is unsat since D has two elements
(push)
(declare-const a D)
(declare-const b D)
(declare-const c D)
(declare-fun r (D) Int)
(assert (> (r a) (r b) (r c)))
(check-sat)
(pop)

; values of U in constant sequences
(push)
(declare-const a E)
(declare-const b E)
(declare-const c E)
(declare-const d E)
(declare-fun r (E) Int)
(assert (> (r a) (r b) (r c) (r d)))
(check-sat)
(pop)

; values of U in constant arrays
(push)
(declare-const a (Array Int U))
(declare-const b (Array Int U))
(assert (= (select a 0) u))
(assert (= (select b 1) u))
(check-sat)
(pop)
