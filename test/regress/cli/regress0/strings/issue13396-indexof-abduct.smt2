; SCRUBBER: sed 's/^(define-fun A () Bool .*)$/abduct/'
; EXPECT: abduct
(set-logic ALL)
(set-option :produce-abducts true)
(declare-const x Int)
(declare-const t String)
(get-abduct A (= 0 (str.indexof (str.++ t t) (str.++ t t) (* x x))))
