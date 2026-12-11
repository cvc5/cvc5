; REQUIRES: unrestricted-mode
; rel.aggr reduces to a set.map whose lambda applies set.fold, which needs
; quantifiers but not higher-order logic.
; CPC checking fails because the signature does not define rel.aggr.
; DISABLE-TESTER: cpc
(set-logic ALL)
(set-info :status unsat)
(declare-const R (Relation Int Int))
(assert (= R (set.insert (tuple 1 2) (tuple 1 3) (set.singleton (tuple 2 5)))))
(assert (set.member 6 ((_ rel.aggr 0) (lambda ((t (Tuple Int Int)) (s Int)) (+ ((_ tuple.select 1) t) s)) 0 R)))
(check-sat)
