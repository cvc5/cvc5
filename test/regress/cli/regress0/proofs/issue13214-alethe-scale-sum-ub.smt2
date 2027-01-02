; COMMAND-LINE: --dump-proofs --proof-format-mode=alethe --dag-thresh=0 --proof-granularity=theory-rewrite --check-proofs
; EXPECT: unsat
; SCRUBBER: grep -E '^unsat$'
(set-logic QF_LIA)
(set-info :status unsat)
(declare-fun x0 () Int)
(declare-fun x1 () Int)
(declare-fun x2 () Int)
(declare-fun x3 () Int)
(assert (and (not (not (> (+ (- x2 x1) (+ x2 x0)) (* -1 (* -3 2))))) (> x0 (+ (* 0 x3) (+ 3 x2)))))
(assert (or (not (not (>= x3 (+ (* 2 -2) (- x1 x2))))) (or (=> (> (- (* 1 -5) (+ x1 -3)) (* 0 -2)) (>= (- (+ 4 x2) (* -3 2)) (+ x1 (* 1 -3)))) (>= (+ (+ 4 1) (- x1 x1)) (* 3 (* 3 x1))))))
(assert (=> (ite (and (<= (+ (+ x1 3) (* -2 x0)) (- x2 (+ x2 x2))) (<= (* 0 (- x2 x1)) (+ x1 (+ 0 -4)))) (=> (< (+ (+ x3 x1) (+ x3 -4)) (+ (* 2 x0) (- x0 5))) (> (- (+ x2 0) x3) (* -1 (- x2 -4)))) (not (= -4 (+ -2 (- 1 x0))))) (not (or (> (- (- x2 1) (* -2 x2)) (* -3 (+ 4 x2))) (= (- 1 (- -4 x1)) (- x0 (* 0 x2)))))))
(assert (> (- x3 (+ x2 x2)) x2))
(assert (or (=> (=> (= (* 2 (- x2 x0)) x0) (< (* 1 -4) 1)) (not (< (+ (+ 1 x0) x0) 2))) (and (and (<= (- (* 0 x2) (* -1 -3)) 5) (<= x1 (+ (* -1 -5) (- x0 x2)))) (not (= x2 (* -1 -4))))))
(assert (< (* -1 (- x1 x0)) x3))
(assert (and (>= (- (* -3 x3) x0) (+ -5 (+ x0 x0))) (or (ite (> x0 (* 3 x1)) (> x2 (+ (* -1 x0) x2)) (> (+ (* 1 x3) (- x3 x3)) x1)) (and (>= (+ (+ x2 x2) (+ x1 0)) (- (+ x3 x0) (+ x3 -3))) (<= x1 2)))))
(assert (>= (- x1 (- x3 2)) (* 0 x1)))
(check-sat)
