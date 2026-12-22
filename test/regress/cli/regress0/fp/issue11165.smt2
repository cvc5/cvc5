; REQUIRES: unrestricted-mode
; COMMAND-LINE: --check-models
; EXPECT: sat
(set-logic QF_BVFP)
(declare-const a (_ BitVec 64))
(assert (= ( (_ fp.to_sbv 64) RTP ((_ to_fp 11 53) RTP a))a))
(check-sat)
