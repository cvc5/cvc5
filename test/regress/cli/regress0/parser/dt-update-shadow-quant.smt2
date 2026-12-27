; Ethos resolves the index of updaters in the current scope in reference files.
; DISABLE-TESTER: cpc-reference
; The name of an updater's selector may be shadowed by a quantified variable.
; EXPECT: unsat
(set-logic ALL)
(declare-datatype P ((mk (fst Int) (snd Int))))
(assert (not (forall ((p P) (fst Int))
  (= ((_ update fst) p fst) (mk fst (snd p))))))
(check-sat)
