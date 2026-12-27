; CPC checking fails since proofs do not disambiguate overloaded selectors in the
; index of updaters.
; DISABLE-TESTER: cpc
; The selector of an updater is determined by the datatype of its argument.
; EXPECT: unsat
(set-logic ALL)
(declare-datatypes ((P 0) (Q 0)) (((mkP (fst Int))) ((mkQ (fst Bool)))))
(declare-const p P)
(declare-const q Q)
(assert (or (not (= ((_ update fst) p 3) (mkP 3)))
            (not (= ((_ update fst) q true) (mkQ true)))))
(check-sat)
