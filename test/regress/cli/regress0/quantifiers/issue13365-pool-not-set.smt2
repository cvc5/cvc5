; REQUIRES: unrestricted-mode
; REQUIRES: no-competition
; EXPECT: (error "Cannot process term (not (set.member 0 L)) in context assertFormula, since it uses the pool L outside of the annotations :pool, :inst-add-to-pool and :skolem-add-to-pool")
; EXIT: 1
(set-logic HO_ALL)
(declare-pool L Int (0 1 2))
(assert (not (set.member 0 L)))
(check-sat)
