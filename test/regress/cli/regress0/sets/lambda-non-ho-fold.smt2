; REQUIRES: unrestricted-mode
; The reduction of set.fold introduces a quantified formula, so the logic must
; have quantifiers, but it need not be higher-order.
(set-logic UFLIAFS)
(set-info :status unsat)
(declare-const S (Set Int))
(assert (= S (set.insert 1 2 (set.singleton 3))))
(assert (not (= (set.fold (lambda ((x Int) (y Int)) (+ x y)) 0 S) 6)))
(check-sat)
