; REQUIRES: unrestricted-mode
; COMMAND-LINE: --fp-exp
; EXPECT: unsat
(set-logic ALL)
(declare-fun var0 () (_ FloatingPoint 3 5))
(declare-fun var1 () (_ FloatingPoint 3 5))
(assert (forall ((VAR2 (_ FloatingPoint 3 5)) (VAR3 (_ FloatingPoint 3 5))) (xor (fp.isPositive var0) (= VAR3 (fp.roundToIntegral RNE var1)) (forall ((VAR1 (_ FloatingPoint 3 5))) (= var0 VAR1)))))
(check-sat)
