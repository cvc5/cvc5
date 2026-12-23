; REQUIRES: unrestricted-mode
; COMMAND-LINE: --no-cbqi --no-e-matching --pool-inst --no-mbqi
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unknown
; EXPECT: unsat
; EXPECT: unknown
; EXPECT: unsat
; EXPECT: unknown
(set-logic ALL)
(set-option :incremental true)
(set-option :global-declarations true)
(declare-pool Seed Int (13))
(declare-fun f (Int) Bool)
(declare-fun g (Int) Bool)
(push 1)
(declare-pool P Int (0))
(assert (forall ((x Int)) (! (g x) :pool (Seed) :inst-add-to-pool (x P))))
(assert (not (g 13)))
(check-sat)
(pop 1)
; The declaration of P survives the pop, including its initial value.
(push 1)
(assert (forall ((x Int)) (! (f x) :pool (P))))
(assert (not (f 0)))
(check-sat)
(pop 1)
; The value 13 added to P during the first query does not survive the pop.
(push 1)
(assert (forall ((x Int)) (! (f x) :pool (P))))
(assert (not (f 13)))
(check-sat)
(pop 1)
; The same instantiation can add 13 to P again in an assumption context.
(check-sat-assuming
  ((forall ((x Int)) (! (g x) :pool (Seed) :inst-add-to-pool (x P)))
   (not (g 13))))
(push 1)
(assert (forall ((x Int)) (! (f x) :pool (P))))
(assert (not (f 13)))
(check-sat)
(pop 1)
; Resetting the assertions also removes additions made in the base context.
(assert (forall ((x Int)) (! (g x) :pool (Seed) :inst-add-to-pool (x P))))
(assert (forall ((x Int)) (! (=> (g x) (f x)) :pool (P))))
(assert (not (f 13)))
(check-sat)
(reset-assertions)
(assert (forall ((x Int)) (! (f x) :pool (P))))
(assert (not (f 13)))
(check-sat)
