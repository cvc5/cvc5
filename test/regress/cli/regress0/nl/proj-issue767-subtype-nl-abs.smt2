; Ethos does not support mixed integer and real arithmetic in reference files.
; DISABLE-TESTER: cpc-reference
; EXPECT: unsat
(set-logic ALL)
(declare-fun a () Int)                                                             
(declare-fun b () Int)                                                             
(assert (> b 0))                                                                   
(assert (not (= (/ (* a b) b) a)))                                                 
(check-sat)  
