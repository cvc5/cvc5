; EXPECT: sat
(set-logic ALL)
(declare-datatype Pair (par (X Y) ((pair (fst X) (snd Y)))))
(declare-datatype Color ((red) (green)))

; The alias can reorder, fix, repeat, or ignore parameters.
(define-sort Swap (X Y) (Pair Y X))
(define-sort IntPair (X) (Pair Int X))
(define-sort Both (X) (Pair X X))
(define-sort K (X) Color)
(define-sort Flip (X Y) (Tuple Y X))

(declare-const a (Swap Int Bool))
(declare-const b (IntPair Bool))
(declare-const c (Both Bool))
(declare-const d (K Int))
(declare-const e (Flip Int Bool))
(assert (= a (pair false 2)))
(assert (= b (pair 2 false)))
(assert (= c (pair true false)))
(assert (= d red))
(assert (= e (tuple true 1)))
(check-sat)
