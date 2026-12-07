; The rewrite (= tuple.unit tuple.unit) = true should not be proven by dt-inst,
; whose tuple form concludes (= true (= t (tuple ...))).
(set-logic ALL)
(set-info :status unsat)
(declare-fun x () Int)
(assert (not (= ((_ tuple.select 1) (tuple x tuple.unit)) tuple.unit)))
(check-sat)
