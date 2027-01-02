; DISABLE-TESTER: dump
; REQUIRES: no-competition
; SCRUBBER: grep -o "expecting bit-width > 0"
; EXPECT: expecting bit-width > 0
; EXIT: 1
(set-logic QF_FP)
(declare-const x Float32)
(assert
  (not
    (=
      ((_ fp.to_ubv 0) RNE x)
      ((_ fp.to_ubv 0) RNE ((_ to_fp 8 24) RNE 1.0)))))
(check-sat)
