; COMMAND-LINE: --produce-unsat-cores
; COMMAND-LINE: --produce-unsat-cores --check-models
; COMMAND-LINE:
; EXPECT: sat
; EXPECT: ((o0 (some false)) (o1 none) ((val o1) false) ((ite (val o1) o1 o0) (some false)) ((ite (val o1) o0 o1) none))
; EXPECT: ((x nil) ((hd x) false) ((tl x) nil) ((hd (tl x)) false) ((ite (hd x) x y) (cons true nil)) ((ite (= (tl x) nil) y x) (cons true nil)) ((ite (hd (tl x)) y x) nil))
; The value of a selector applied to the wrong constructor (e.g. (val o1) with
; o1 = none) is unspecified, but all values returned by get-value must come
; from a single model, so (val o1) must have the same value on its own and as a
; subterm of the ite terms.
(set-logic QF_DT)
(set-option :produce-models true)
(declare-datatypes ((O 0)) (((none) (some (val Bool)))))
(declare-datatypes ((L 0)) (((nil) (cons (hd Bool) (tl L)))))
(declare-fun o0 () O)
(declare-fun o1 () O)
(declare-fun x () L)
(declare-fun y () L)
(assert (= o0 (some false)))
(assert (= y (cons true nil)))
(check-sat)
(get-value (o0 o1 (val o1) (ite (val o1) o1 o0) (ite (val o1) o0 o1)))
(get-value (x (hd x) (tl x) (hd (tl x)) (ite (hd x) x y) (ite (= (tl x) nil) y x) (ite (hd (tl x)) y x)))
