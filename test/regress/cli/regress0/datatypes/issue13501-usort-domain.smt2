; SCRUBBER: grep -E "sat|cardinality"
; EXPECT: sat
; EXPECT: ; cardinality of U is 2
(set-logic ALL)
(set-option :produce-models true)
(declare-sort U 0)
(declare-datatypes ((D 0)) (((C (sel U)))))
(declare-const a D)
(declare-const b D)
(declare-fun r (D) Int)
(assert (> (r a) (r b)))
(check-sat)
(get-model)
