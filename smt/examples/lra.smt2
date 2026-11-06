; Both branches bound x+y by at most 1, while the last two facts force x+y>2.
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(declare-const p Bool)
(assert (= (+ x y) (ite p 0 1)))
(assert (> x 2))
(assert (>= y 0))
(check-sat)
