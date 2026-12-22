; REQUIRES: normaliz
; REQUIRES: unrestricted-mode
; The Coins example of docs/theories/lia-star.rst. The first argument of
; int.star-contains is a function defined with define-fun, which
; preprocessing replaces by its lambda before TheoryArith::ppStaticRewrite
; requires a lambda. Nickels, dimes and quarters can pay 40 = 25 + 10 + 5
; cents, but not 42 cents.
(set-logic HO_ALL)
(set-option :incremental true)
(define-fun coin ((c Int)) Bool (or (= c 5) (= c 10) (= c 25)))

(set-info :status sat)
(push 1)
(assert (int.star-contains coin 40))
(check-sat)
(pop 1)

(set-info :status unsat)
(push 1)
(assert (int.star-contains coin 42))
(check-sat)
(pop 1)
