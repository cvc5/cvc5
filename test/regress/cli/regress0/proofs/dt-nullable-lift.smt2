; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const x (Nullable Int))
(declare-const y (Nullable Int))
(declare-fun g (Int Int) Int)
(assert
  (or
    ; dt-nullable-lift-null
    (not (= (nullable.lift g x (as nullable.null (Nullable Int)))
            (as nullable.null (Nullable Int))))
    ; dt-nullable-lift-some
    (not (= ((_ nullable.lift +) (nullable.some 1) (nullable.some 2))
            (nullable.some 3)))
    (not (= (nullable.lift g (nullable.some 1) (nullable.some 2))
            (nullable.some (g 1 2))))
    ; dt-nullable-lift-elim
    (and (= (nullable.lift (lambda ((a Int) (b Int)) (- a b)) x y)
            (nullable.some 0))
         (or (= x (as nullable.null (Nullable Int)))
             (= y (as nullable.null (Nullable Int)))))
    (and (= (nullable.lift g x y) (nullable.some 0))
         (= x (as nullable.null (Nullable Int))))))
(check-sat)
