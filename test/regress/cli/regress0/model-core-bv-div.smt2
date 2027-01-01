; REQUIRES: no-safe-mode
; COMMAND-LINE: --incremental --produce-models --model-cores=simple
; SCRUBBER: sed -E 's/\(define-fun ([a-z0-9]+) .*/\1/'
; EXPECT: sat
; EXPECT: (
; EXPECT: x1
; EXPECT: y1
; EXPECT: )
; EXPECT: sat
; EXPECT: (
; EXPECT: x2
; EXPECT: y2
; EXPECT: )
; EXPECT: sat
; EXPECT: (
; EXPECT: y3
; EXPECT: )
; EXPECT: sat
; EXPECT: (
; EXPECT: x4
; EXPECT: )
; See issue #13507. Each query forces one of the arguments of a division or
; remainder to be zero, and prints the names of the symbols in the model core.
; This is done by two assertions so that preprocessing does not solve for it.
(set-logic QF_BV)
(declare-const x1 (_ BitVec 4))
(declare-const y1 (_ BitVec 4))
(declare-const x2 (_ BitVec 4))
(declare-const y2 (_ BitVec 4))
(declare-const x3 (_ BitVec 4))
(declare-const y3 (_ BitVec 4))
(declare-const x4 (_ BitVec 4))
(declare-const y4 (_ BitVec 4))

; (bvudiv #b0000 y1) is #b1111 if y1 is zero, hence y1 is required
(push)
(assert (bvult x1 #b0010))
(assert (distinct x1 #b0001))
(assert (= (bvudiv x1 y1) #b0000))
(check-sat)
(get-model)
(pop)

; (bvurem x2 #b0000) is x2, hence x2 is required
(push)
(assert (bvult y2 #b0010))
(assert (= (bvurem x2 y2) #b0011))
(check-sat)
(get-model)
(pop)

; (bvudiv x3 #b0000) is always #b1111, hence x3 is not required
(push)
(assert (bvult y3 #b0010))
(assert (distinct y3 #b0001))
(assert (= (bvudiv x3 y3) #b1111))
(check-sat)
(get-model)
(pop)

; (bvurem #b0000 y4) is always #b0000, hence y4 is not required
(push)
(assert (bvult x4 #b0010))
(assert (distinct x4 #b0001))
(assert (= (bvurem x4 y4) #b0000))
(check-sat)
(get-model)
(pop)
