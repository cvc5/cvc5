; REQUIRES: unrestricted-mode
; EXPECT: 6
; EXPECT: 6
; EXPECT: 6
; EXPECT: 6
; EXPECT: 6
(set-logic ALL)
(simplify (piand 4 15 6))
(simplify (piand 4 6 15))
(simplify (piand 4 15 22))
(simplify (piand 4 14 6))
(simplify (piand 4 6 6))
