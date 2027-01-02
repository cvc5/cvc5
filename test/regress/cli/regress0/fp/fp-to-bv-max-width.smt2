; EXPECT: sat
(set-logic QF_FP)
(assert
  (=
    ((_ fp.to_ubv 4294967295) RNE ((_ to_fp 8 24) RNE 1.0))
    ((_ fp.to_ubv 4294967295) RNE ((_ to_fp 8 24) RNE 1.0))))
(assert
  (=
    ((_ fp.to_sbv 4294967295) RNE (fp.neg ((_ to_fp 8 24) RNE 1.0)))
    ((_ fp.to_sbv 4294967295) RNE (fp.neg ((_ to_fp 8 24) RNE 1.0)))))
(check-sat)
