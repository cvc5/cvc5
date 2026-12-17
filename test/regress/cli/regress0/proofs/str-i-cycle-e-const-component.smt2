; COMMAND-LINE: --no-strings-eager-solver
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(assert (<= (str.len (str.substr (str.++ "abc" x "aab") 2 2)) 1))
(check-sat)
