; The rewrite (= tuple.unit tuple.unit) = true is proven by the tuple form of
; dt-inst, which concludes (= true (= t (tuple ...))), followed by symm.
(set-logic ALL)
(set-info :status unsat)
(declare-fun x () Int)
(assert (not (= ((_ tuple.select 1) (tuple x tuple.unit)) tuple.unit)))
(check-sat)
