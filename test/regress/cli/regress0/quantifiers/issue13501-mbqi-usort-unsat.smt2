; COMMAND-LINE: --mbqi -i
; COMMAND-LINE: --mbqi-enum -i
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
(set-logic ALL)
(declare-sort U 0)
(declare-datatypes ((D 0) (E 0))
  (((C (s1 U) (s2 U))) ((F (f1 D) (f2 D)))))
(declare-datatypes ((P 2)) ((par (X Y) ((mkp (fst X) (snd Y))))))
; U has one element, hence D, E and (P U U) have one element
(assert (forall ((x U) (y U)) (= x y)))

(push)
(declare-const a D)
(declare-const b D)
(declare-fun r (D) Int)
(assert (> (r a) (r b)))
(check-sat)
(pop)

; the elements of U are nested below two constructors
(push)
(declare-const a E)
(declare-const b E)
(declare-fun r (E) Int)
(assert (> (r a) (r b)))
(check-sat)
(pop)

(push)
(declare-const a (P U U))
(declare-const b (P U U))
(declare-fun r ((P U U)) Int)
(assert (> (r a) (r b)))
(check-sat)
(pop)
