; REQUIRES: no-competition
; DISABLE-TESTER: dump
; EXPECT: (error "Error in option parsing: strings-alpha-card = 127 is not a legal setting, value should be at least 128.")
; EXPECT: 196608
(set-logic QF_SLIA)
(set-option :strings-alpha-card 127)
(get-option :strings-alpha-card)
