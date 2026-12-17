; EXPECT: re.none
; EXPECT: re.none
; The rewriter shows that the intersection of the complement of a regular
; expression with one it includes is empty. Here (re.++ x R y) includes
; (re.++ x (re.inter R S) y), where R is a star in the first query and a union
; in the second. The inclusion of an intersection in a star must not be lost.
(set-logic ALL)
(simplify (re.inter
  (re.comp (re.++ (str.to_re "x") (re.* (str.to_re "ab")) (str.to_re "y")))
  (re.++ (str.to_re "x")
         (re.inter (re.* (str.to_re "ab")) (re.++ (re.range "a" "c") (re.* (re.range "a" "c"))))
         (str.to_re "y"))))
(simplify (re.inter
  (re.comp (re.++ (str.to_re "x") (re.union (str.to_re "ab") (re.range "d" "e")) (str.to_re "y")))
  (re.++ (str.to_re "x")
         (re.inter (re.union (str.to_re "ab") (re.range "d" "e")) (re.++ (re.range "a" "c") (re.* (re.range "a" "c"))))
         (str.to_re "y"))))
