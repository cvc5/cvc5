; COMMAND-LINE: --incremental --finite-model-find
; EXPECT: sat
; EXPECT: (((= a (store b x 1)) true))
; EXPECT: unsat

(set-logic ALL)
(set-option :produce-models true)
(declare-sort S 0)
(declare-const x S)
(assert (forall ((y S)) (= x y)))
(declare-const a (Array S Int))
(declare-const b (Array S Int))
(assert (= (select a x) 1))
(assert (= (select b x) 0))
(check-sat)
(get-value ((= a (store b x 1))))
(assert (distinct a (store b x 1)))
(check-sat)
