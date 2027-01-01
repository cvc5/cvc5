; COMMAND-LINE: --mbqi
; COMMAND-LINE: --mbqi-enum
; EXPECT: sat
; EXPECT: (((or (= a N) (= (sel a) (sel b))) true))
(set-logic ALL)
(set-option :produce-models true)
(declare-sort U 0)
(declare-datatypes ((D 0)) (((C (sel U)) (N))))
(declare-const a D)
(declare-const b D)
(declare-fun r (D) Bool)
(assert (r a))
(assert (forall ((x U)) (= x (sel b))))
(check-sat)
(get-value ((or (= a N) (= (sel a) (sel b)))))
