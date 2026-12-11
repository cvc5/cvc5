; EXPECT: unsat
(set-logic ALL)
(set-info :smt-lib-version 2.6)

;; Note that 0x0D00 = 3328 decimal
(define-fun in_range1 ((x (_ BitVec 16))) Bool
  (and (bvule #x0000 x) (bvule x #x0D00)))

(define-fun in_range2 ((x Int)) Bool
  (and (<= 0 x) (<= x 3328)))

(declare-const left (_ BitVec 16))
(assert (in_range1 left))

(declare-const right (_ BitVec 16))
(assert (in_range1 right))

(declare-const left32 Int)
(assert (= (bv2nat left) left32))
(assert (in_range2 left32))

(declare-const right32 Int)
(assert (= (bv2nat right) right32))
(assert (in_range2 right32))

(declare-const r1 Int)
(assert (= r1 (+ left32 right32)))

(assert
  (not (<= 0 r1)))

(check-sat)
