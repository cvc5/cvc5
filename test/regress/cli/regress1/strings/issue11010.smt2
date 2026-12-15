; EXPECT: sat
(set-logic ALL)
(set-option :produce-models true)

(declare-fun |stdin0| () String)

(assert (= (str.len stdin0) 4))
(assert (let ((_let_1 (str.substr stdin0 0 4))) 
(let ((_let_2 (str.++ (str.substr _let_1 3 1) (str.++ (str.substr _let_1 2 1) (str.++ (str.substr _let_1 1 1) (str.substr _let_1 0 1)))))) 
(let ((_let_3 (str.++ (str.substr _let_2 3 1) (str.++ (str.substr _let_2 2 1) (str.++ (str.substr _let_2 1 1) (str.substr _let_2 0 1)))))) 
(bvslt (concat (concat (concat ((_ int2bv 8) (str.to_code (str.substr _let_3 0 1))) ((_ int2bv 8) (str.to_code (str.substr _let_3 1 1)))) 
((_ int2bv 8) (str.to_code (str.substr _let_3 2 1)))) ((_ int2bv 8) (str.to_code (str.substr _let_3 3 1)))) (_ bv17 32))))))
(assert 
(let ((_let_1 (str.substr stdin0 0 4))) 
(let ((_let_2 (str.++ (str.substr _let_1 3 1) (str.++ (str.substr _let_1 2 1) (str.++ (str.substr _let_1 1 1) (str.substr _let_1 0 1)))))) 
(let ((_let_3 (str.++ (str.substr _let_2 3 1) (str.++ (str.substr _let_2 2 1) (str.++ (str.substr _let_2 1 1) (str.substr _let_2 0 1)))))) 
(let ((_let_4 (str.++ (str.substr _let_3 3 1) (str.++ (str.substr _let_3 2 1) (str.++ (str.substr _let_3 1 1) (str.substr _let_3 0 1)))))) 
(let ((_let_5 (str.++ (str.substr _let_4 3 1) (str.++ (str.substr _let_4 2 1) (str.++ (str.substr _let_4 1 1) (str.substr _let_4 0 1)))))) 
(bvsgt (concat (concat (concat ((_ int2bv 8) (str.to_code (str.substr _let_5 0 1))) ((_ int2bv 8) (str.to_code (str.substr _let_5 1 1)))) 
((_ int2bv 8) (str.to_code (str.substr _let_5 2 1)))) ((_ int2bv 8) (str.to_code (str.substr _let_5 3 1)))) (_ bv3 32))))))))

(check-sat)
