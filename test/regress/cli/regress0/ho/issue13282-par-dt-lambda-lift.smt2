; REQUIRES: unrestricted-mode
; EXPECT: unknown
(set-logic HO_ALL)
(declare-sort P 1)
(declare-sort R 0)
(declare-datatype C (par (T) ((mk (fst T)))))
(declare-fun in ((C Int) R) Bool)
(declare-const intent (-> (-> (C Int) Bool) R))
(assert (forall ((p (-> (C Int) Bool)) (x (C Int))) (= (in x (intent p)) (p x))))
(declare-fun inZ (Int (P Int)) Bool)
(declare-const s (P Int))
(assert (not (= (intent (lambda ((x (C Int))) (inZ (fst x) s))) (intent (lambda ((x (C Int))) false)))))
(check-sat)
