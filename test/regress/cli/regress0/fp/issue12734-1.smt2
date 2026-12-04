; REQUIRES: unrestricted-mode
; COMMAND-LINE: --check-models
; EXPECT: sat
; EXPECT: ((x #b1000) (y #b10000000000000000000000000000000))
; Constant folding fp.to_sbv of -2^{n-1}, i.e., to the minimum signed value of
; the target bit-width, failed a SymFPU precondition (negating 2^{n-1}) when
; cvc5 is configured without MPFR.
(set-logic QF_BVFP)
(set-option :produce-models true)
(declare-const x (_ BitVec 4))
(declare-const y (_ BitVec 32))
; -8.0
(assert (= x ((_ fp.to_sbv 4) RNE (fp #b1 #b10000010 #b00000000000000000000000))))
; -2^31
(assert (= y ((_ fp.to_sbv 32) RTZ (fp #b1 #b10011110 #b00000000000000000000000))))
(check-sat)
(get-value (x y))
