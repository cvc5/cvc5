; COMMAND-LINE: --incremental
; EXPECT: sat
; EXPECT: sat
(set-logic ALL)
(declare-datatypes ((Pair 2)) ((par (T S) ((pair (first T) (second S))))))
(declare-datatypes ((Lst 1)) ((par (T) ((nl) (cns (hd T) (tl (Lst T)))))))
(declare-const p (Pair Int Bool))
(assert (= (= p (pair 1 false)) (= p ((as pair (Pair Int Bool)) 1 false))))
(assert (= p (pair 1 false)))
(check-sat)
(declare-const l (Lst Int))
(assert (= (= l (cns 1 (as nl (Lst Int)))) (= l ((as cns (Lst Int)) 1 (as nl (Lst Int))))))
(assert (= l (cns 1 (as nl (Lst Int)))))
(check-sat)
