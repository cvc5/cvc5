; REQUIRES: unrestricted-mode
; COMMAND-LINE: --sygus-inst
; EXPECT: unsat
(set-logic HO_ALL)
(declare-sort $$unsorted 0)
(assert (not (forall ((F (-> $$unsorted $$unsorted))) (exists ((G (-> $$unsorted $$unsorted))) (=> (and (forall ((P (-> (-> $$unsorted $$unsorted) Bool))) (=> (and (@ P F) (forall ((H (-> $$unsorted $$unsorted))) (=> (@ P H) (@ P (lambda ((T $$unsorted)) (@ F (@ H T))))))) (@ P G))) (exists ((X $$unsorted)) (and (= (@ G X) X) (forall ((Y $$unsorted)) (=> (= (@ G Y) Y) (= X Y)))))) (exists ((Y $$unsorted)) (= (@ F Y) Y)))))))
(check-sat)
