; EXPECT: sat
; EXPECT: unsat
; EXPECT: unsat
; EXPECT: unsat
; (mk 1) and ((as mk (P Int)) 1) are the same index, so read-over-write must
; not treat them as different indices before they are normalized.
(set-logic ALL)
(set-option :incremental true)
(declare-datatypes ((P 1)) ((par (T) ((mk (sel T))))))
(declare-fun arr () (Array (P Int) Int))
(push 1)
(assert (not (= (select (store arr (mk 1) 5) ((as mk (P Int)) 1)) (select arr ((as mk (P Int)) 1)))))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (select (store arr (mk 1) 5) ((as mk (P Int)) 1)) 5)))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (select (store (store arr ((as mk (P Int)) 1) 5) (mk 2) 6) (mk 1)) 5)))
(check-sat)
(pop 1)
(push 1)
(assert (not (= (select (store (store arr (mk 1) 5) ((as mk (P Int)) 1) 6) (mk 1)) 6)))
(check-sat)
(pop 1)
