(conflict-lia
  (premises
    (a (<= (+ (* 3 x) (* 2 y)) 4))
    (b (<= 1 y))
    (c (<= 1 (* 2 x))))
  (proof
    (cut upper 3 (a 1) (b 2))
    (cut lower 2 (c 1))
    (cut impossible 1 (upper 1) (lower 1))
    (contradiction impossible)))
