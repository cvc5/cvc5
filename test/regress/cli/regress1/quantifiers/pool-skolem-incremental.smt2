; REQUIRES: unrestricted-mode
; COMMAND-LINE: --no-cbqi --no-e-matching --pool-inst --no-mbqi
; EXPECT: unsat
; EXPECT: unknown
(set-logic ALL)
(set-option :incremental true)
(declare-pool P Int (0))
(declare-fun f (Int) Bool)
(declare-fun g (Int) Bool)
(declare-fun h (Int) Bool)
(push 1)
(assert (not (forall ((x Int)) (! (or (g 17) (h x)) :skolem-add-to-pool (17 P)))))
(assert (forall ((x Int)) (! (g x) :pool (P))))
(check-sat)
(pop 1)
; Skolemization added 17 to P only in the popped scope.
(push 1)
(assert (forall ((x Int)) (! (f x) :pool (P))))
(assert (not (f 17)))
(check-sat)
(pop 1)
