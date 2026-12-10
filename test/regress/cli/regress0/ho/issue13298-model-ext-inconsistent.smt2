; REQUIRES: unrestricted-mode
; COMMAND-LINE: --mbqi --no-e-matching --rlimit=30000
; EXPECT: unknown
(set-logic HO_ALL)
(declare-sort $ 0)
(declare-fun t ($ $) Bool)
(declare-fun tp () $)
(declare-fun ptp ($ $) $)
(declare-fun pt ((-> $ Bool)) $)
(assert (= (forall ((p $)) true) (forall ((p (-> $ Bool)) (X (-> $ Bool))) (=> (= (pt (lambda ((tp $)) (p tp))) (pt (lambda ((ptp $)) (X ptp)))) (@ (lambda ((p (-> $ Bool))) (exists ((X $)) (and (p tp)))) (lambda ((tp $)) (X tp))) (@ (lambda ((ptp (-> $ Bool))) (exists ((X $)) (and (p tp) (forall ((X $)) (or (p X)))))) (lambda ((tp $)) (p tp)))))))
(assert (exists ((X $)) (not (@ (t X) (@ (ptp (@ (ptp tp) tp)) tp)))))
(assert (or (forall ((A $)) (or (@ (t tp) tp)))))
(check-sat)
