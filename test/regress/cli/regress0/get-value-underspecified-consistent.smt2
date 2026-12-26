; COMMAND-LINE: --produce-unsat-cores
; COMMAND-LINE: --produce-proofs
; COMMAND-LINE:
; EXPECT: sat
; EXPECT: ((s (as seq.empty (Seq Int))) (x 0) (b false) (S (as set.empty (Set Int))) (y 0) (T (set.singleton 0)))
; EXPECT: (((= x 0) true) ((< x 0) false) ((> x 0) false) ((= y 0) true) ((set.member 0 T) true))
; The variables x and y are eliminated by their definitions, which are
; applications of seq.nth and set.choose that are unspecified in the model
; (s and S are empty). All values returned by get-value must come from one
; model of the assertions, e.g. at most one of (= x 0), (< x 0), (> x 0) holds,
; and b must be the value of (> x 0).
(set-logic ALL)
(set-option :produce-models true)
(declare-const s (Seq Int))
(declare-const x Int)
(declare-const b Bool)
(declare-const S (Set Int))
(declare-const T (Set Int))
(declare-const y Int)
(assert (= x (seq.nth s 0)))
(assert (= b (> x 0)))
(assert (= y (set.choose S)))
(assert (= T (set.inter (set.singleton y) (set.singleton 0))))
(check-sat)
(get-value (s x b S y T))
(get-value ((= x 0) (< x 0) (> x 0) (= y 0) (set.member 0 T)))
