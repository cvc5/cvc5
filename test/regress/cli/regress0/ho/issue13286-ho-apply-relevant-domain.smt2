; REQUIRES: unrestricted-mode
; EXPECT: unknown
(set-logic HO_ALL)
(declare-sort $ 0)
(declare-fun p ((-> $ Bool)) $)
(declare-fun t ((-> $ $ $ Bool)) $)
(assert (exists ((R (-> $ $ $ Bool))) (not (@ (@ (R (t R)) (@ (lambda ((R (-> $ $ $ Bool))) (p (lambda ((Z $)) (@ (@ (R (@ (lambda ((R (-> $ $ $ Bool))) (p (lambda ((p $)) (@ (@ (R p) p) p)))) R)) (@ (lambda ((R (-> $ $ $ Bool))) (p (lambda ((p $)) (@ (@ (R (t R)) p) p)))) R)) Z)))) R)) (@ (lambda ((R (-> $ $ $ Bool))) (p (lambda ((Z $)) (@ (@ (R (@ (lambda ((R (-> $ $ $ Bool))) (p (lambda ((X $)) (exists ((Y $) (Z $)) (@ (@ (R Y) Z) Z))))) R)) (@ (lambda ((R (-> $ $ $ Bool))) (p (lambda ((p $)) (@ (@ (R (t R)) p) p)))) R)) Z)))) R)))))
(check-sat)
