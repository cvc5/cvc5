; COMMAND-LINE: --sat-solver=minisat
; SCRUBBER: sed -e 's/.*((< x (select A x)) \([a-z]*\)) ((< (f x) (f (- 3))) \([a-z]*\)) ((= (< x (select A x)) (< (f x) (f (- 3)))) \([a-z]*\)))$/\1 \2 \3/' | awk 'NF == 3 { if (($1 == $2) == ($3 == "true")) print "consistent"; else print "inconsistent"; next } { print }'
; EXPECT: sat
; EXPECT: consistent
; The value of a Boolean equality returned by get-value must agree with the
; values of its two sides, even when the SAT solver assigned the literal of the
; equality although the assertions do not depend on it.
(set-logic QF_AUFLIA)
(set-option :produce-models true)
(declare-fun x () Int)
(declare-fun A () (Array Int Int))
(declare-fun f (Int) Int)
(assert (or (distinct x 1) (distinct 0 x)))
(assert (or (<= 1 (select A 0)) (=> (= (< x (select A x)) (< (f x) (f (- 3)))) (distinct 0 x))))
(check-sat)
(get-value ((< x (select A x)) (< (f x) (f (- 3))) (= (< x (select A x)) (< (f x) (f (- 3))))))
