; COMMAND-LINE: --produce-proofs
; COMMAND-LINE:
; EXPECT: unsat
; EXPECT: (A1 A2 A3 A4 A5 A6)
; The query is unsat, but it is sat if any one of A1, ..., A6 is dropped, so
; the only correct set of unsat assumptions is all six. With the UF symmetry
; breaker enabled under proofs, cvc5 returned (A3 A4 A6), which is not
; unsat together with the assertions.
(set-option :produce-unsat-assumptions true)
(set-logic QF_UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun c () U)
(declare-fun f (U) U)
(declare-const A1 Bool)
(declare-const A2 Bool)
(declare-const A3 Bool)
(declare-const A4 Bool)
(declare-const A5 Bool)
(declare-const A6 Bool)
(assert (= A1 (or (= (f a) a) (= (f a) b) (= (f a) c))))
(assert (= A2 (or (= (f b) a) (= (f b) b) (= (f b) c))))
(assert (= A3 (or (= (f c) a) (= (f c) b) (= (f c) c))))
(assert (= A4 (not (= (f a) a))))
(assert (= A5 (not (= (f b) b))))
(assert (= A6 (not (= (f c) c))))
(assert (distinct (f a) (f b) (f c)))
(assert (= (f (f a)) a))
(assert (= (f (f b)) b))
(assert (= (f (f c)) c))
(check-sat-assuming (A1 A2 A3 A4 A5 A6))
(get-unsat-assumptions)
