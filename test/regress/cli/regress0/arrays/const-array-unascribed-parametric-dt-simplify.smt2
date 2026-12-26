; EXPECT: ((as const (Array Int (Option Int))) ((as some (Option Int)) 1))
; EXPECT: true
; EXPECT: false
; EXPECT: ((as some (Option (Option Int))) ((as some (Option Int)) 1))
; EXPECT: ((as const (Array Int (Pair Int (Option Bool)))) ((as pair (Pair Int (Option Bool))) 1 ((as some (Option Bool)) true)))
; EXPECT: ((as const (Array Int R)) (mkR ((as some (Option Int)) 3)))
; A constant array whose value is a constructor application of a parametric
; datatype without type ascription is accepted and stores the value in its
; normal form, so it is the same constant as the one built from the ascribed
; value.
(set-logic ALL)
(declare-datatypes ((Option 1)) ((par (X) ((none) (some (val X))))))
(declare-datatypes ((Pair 2)) ((par (X Y) ((pair (fst X) (snd Y))))))
(declare-datatype R ((mkR (r (Option Int)))))
(simplify ((as const (Array Int (Option Int))) (some 1)))
(simplify (= ((as const (Array Int (Option Int))) (some 1)) ((as const (Array Int (Option Int))) ((as some (Option Int)) 1))))
(simplify (= ((as const (Array Int (Option Int))) (some 1)) ((as const (Array Int (Option Int))) ((as some (Option Int)) 2))))
(simplify (select ((as const (Array Int (Option (Option Int)))) (some (some 1))) 0))
(simplify ((as const (Array Int (Pair Int (Option Bool)))) (pair 1 (some true))))
(simplify ((as const (Array Int R)) (mkR (some 3))))
