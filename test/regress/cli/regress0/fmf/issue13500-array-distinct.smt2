; COMMAND-LINE: --finite-model-find
; EXPECT: sat
; EXPECT: (((distinct (select y x) (select a x) (select b x)) true))
; U has one element, hence y must differ from a and b at x. We previously gave
; b and y values that differ only in their default values.
(set-logic AUFLIA)
(set-option :produce-models true)
(declare-sort U 0)
(declare-fun x () U)
(declare-fun a () (Array U Int))
(declare-fun b () (Array U Int))
(declare-fun y () (Array U Int))
(assert (forall ((z U)) (= z x)))
(assert (= (select a x) 1))
(assert (= (select b x) 0))
(assert (not (= y a)))
(assert (not (= y b)))
(check-sat)
(get-value ((distinct (select y x) (select a x) (select b x))))
