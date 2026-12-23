; REQUIRES: unrestricted-mode
; DISABLE-TESTER: dump
; COMMAND-LINE: --incremental --finite-model-find --lemma-inprocess=full
; COMMAND-LINE: --incremental --finite-model-find --lemma-inprocess=light
; SCRUBBER: grep -o "lemma inprocessing not supported with incremental solving"
; EXPECT: lemma inprocessing not supported with incremental solving
; EXIT: 1
; The second query is satisfiable. Lemma inprocessing could make it unsat, since
; it simplifies lemmas using literals that depend on the assumptions of the first.
(set-logic UF)
(declare-sort U 0)
(declare-fun p (U U) Bool)
(declare-fun f (U) U)
(declare-const x U)
(declare-const y U)
(declare-const z U)
(assert (or (forall ((v U)) (not (= (f v) x))) (not (= y x))))
(assert (or (not (forall ((v U)) (or (p v z) (= v y)))) (= y x)))
(assert (or (not (p z (f z))) (forall ((v U)) (or (p v z) (= v y)))))
(assert (or (p z (f z)) (= y x)))
(check-sat-assuming ((= (f y) y)))
(check-sat)
