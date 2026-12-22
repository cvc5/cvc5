; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic ALL)
(declare-datatypes ((Unit 0)) (((unity))))
(declare-codatatypes ((Stream 0)) (((cons (head Unit) (tail Stream)))))
(declare-const x Stream)
(declare-const y Stream)
(assert (not (= x y)))
(check-sat)
