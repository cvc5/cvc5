; REQUIRES: unrestricted-mode
; COMMAND-LINE: --check-models
; EXPECT: sat
; Constant folding fp.to_sbv of -2^n, which is undefined, failed a SymFPU
; precondition when cvc5 is configured without MPFR: SymFPU also negates the
; rounded significand for undefined results, which is 2^{n-1} for -2^n.
(set-logic QF_BVFP)
(declare-const x (_ BitVec 32))
; -2^32
(assert (= x ((_ fp.to_sbv 32) RNE (fp #b1 #b10011111 #b00000000000000000000000))))
(check-sat)
