; Tests dt-collapse-tester on an annotated nullary constructor of a parametric
; datatype, whose tester refers to the unannotated constructor.
; EXPECT: unsat
(set-logic QF_DT)
(declare-datatypes ((Opt 1)) ((par (T) ((none) (some (val T))))))
(assert (not ((_ is none) (as none (Opt Bool)))))
(check-sat)
