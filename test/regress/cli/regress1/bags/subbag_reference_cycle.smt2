; REQUIRES: unrestricted-mode
; A SQL table c of two rows refers to a table a, and a and b refer to each other,
; each of a and b within four rows: the queries over c differ on a database
; whose a and b hold one row each.
(set-logic HO_ALL)
(set-info :status sat)
(set-option :uf-lazy-ll true)
(set-option :fmf-bound true)
(declare-const c__r1 (Tuple (Nullable Int) (Nullable Int) (Nullable Int)))
(declare-const c__r2 (Tuple (Nullable Int) (Nullable Int) (Nullable Int)))
(declare-const a (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const a__r1 (Tuple (Nullable Int) (Nullable Int)))
(declare-const a__r2 (Tuple (Nullable Int) (Nullable Int)))
(declare-const a__r3 (Tuple (Nullable Int) (Nullable Int)))
(declare-const a__r4 (Tuple (Nullable Int) (Nullable Int)))
(declare-const b (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const b__r1 (Tuple (Nullable Int) (Nullable Int)))
(declare-const b__r2 (Tuple (Nullable Int) (Nullable Int)))
(declare-const b__r3 (Tuple (Nullable Int) (Nullable Int)))
(declare-const b__r4 (Tuple (Nullable Int) (Nullable Int)))
; c: row 1 of 2
(assert (and (nullable.is_some ((_ tuple.select 0) c__r1)) (nullable.is_some ((_ tuple.select 1) c__r1))))
; c: row 2 of 2
(assert (and (nullable.is_some ((_ tuple.select 0) c__r2)) (nullable.is_some ((_ tuple.select 1) c__r2)) (not (= ((_ tuple.project 0) c__r2) ((_ tuple.project 0) c__r1)))))
; a: at most 4 rows
(assert (bag.subbag a (bag.union_disjoint (bag.union_disjoint (bag.union_disjoint (bag a__r1 1) (bag a__r2 1)) (bag a__r3 1)) (bag a__r4 1))))
; a: column 0 is NOT NULL
(assert (= (bag.filter (lambda ((n__0 (Tuple (Nullable Int) (Nullable Int)))) (= ((_ tuple.select 0) n__0) (as nullable.null (Nullable Int)))) a) (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int))))))
; a: column 1 is NOT NULL
(assert (= (bag.filter (lambda ((n__0 (Tuple (Nullable Int) (Nullable Int)))) (= ((_ tuple.select 1) n__0) (as nullable.null (Nullable Int)))) a) (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int))))))
; a: key (0): no two rows agree on it
(assert (let ((_let_1 ((_ table.project 0) a))) (= (bag.setof _let_1) _let_1)))
; c: columns (1) reference a (0): every non-null value is the parent's
(assert (bag.subbag (bag.setof ((_ table.project 1) (bag.union_disjoint (bag c__r1 1) (bag c__r2 1)))) (bag.setof ((_ table.project 0) a))))
; b: at most 4 rows
(assert (bag.subbag b (bag.union_disjoint (bag.union_disjoint (bag.union_disjoint (bag b__r1 1) (bag b__r2 1)) (bag b__r3 1)) (bag b__r4 1))))
; b: column 0 is NOT NULL
(assert (= (bag.filter (lambda ((n__0 (Tuple (Nullable Int) (Nullable Int)))) (= ((_ tuple.select 0) n__0) (as nullable.null (Nullable Int)))) b) (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int))))))
; b: column 1 is NOT NULL
(assert (= (bag.filter (lambda ((n__0 (Tuple (Nullable Int) (Nullable Int)))) (= ((_ tuple.select 1) n__0) (as nullable.null (Nullable Int)))) b) (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int))))))
; b: key (0): no two rows agree on it
(assert (let ((_let_1 ((_ table.project 0) b))) (= (bag.setof _let_1) _let_1)))
; a: columns (1) reference b (0): every non-null value is the parent's
(assert (bag.subbag (bag.setof ((_ table.project 1) a)) (bag.setof ((_ table.project 0) b))))
; b: columns (1) reference a (0): every non-null value is the parent's
(assert (bag.subbag (bag.setof ((_ table.project 1) b)) (bag.setof ((_ table.project 0) a))))
; the two queries differ
(assert (not (= ((_ table.project 2) (bag.union_disjoint (bag c__r1 1) (bag c__r2 1))) (bag.setof ((_ table.project 0) ((_ table.project 2) (bag.union_disjoint (bag c__r1 1) (bag c__r2 1))))))))
(check-sat)
