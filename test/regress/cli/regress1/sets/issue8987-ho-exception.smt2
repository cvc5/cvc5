; REQUIRES: unrestricted-mode
; EXPECT: sat
; rel.project is supported in logics that are not higher-order, since its
; reduction is a set.map of a lambda without free variables.
(set-logic ALL)

(declare-fun e () (Relation String))
(declare-fun v () Int)
(assert (and (= (str.from_int v) (str.from_int 0)) (= (rel.project e) (rel.project (set.singleton (tuple ""))))))
(check-sat)
