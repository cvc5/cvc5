; SCRUBBER: sed -e 's/^((b false) ((ite b 1 2) 2))$/consistent/' -e 's/^((b true) ((ite b 1 2) 1))$/consistent/'
; EXPECT: sat
; EXPECT: consistent
; The value of b returned by get-value must agree with the value of
; (ite b 1 2), also when the answer comes from verifying the candidate model.
(set-logic UFLIA)
(set-option :produce-models true)
(declare-fun b () Bool)
(declare-fun x () Int)
(declare-fun f (Int) Int)
(assert (or b (= x 0)))
(assert (forall ((q Int)) (= (f q) x)))
(check-sat)
(get-value (b (ite b 1 2)))
