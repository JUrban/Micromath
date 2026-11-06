(primo-conflicts
  (version 2)
  (logic QF_LRA)
  (signature (declare-fun x () Real) (declare-fun y () Real) (declare-fun p () Bool))
  ; This producer section is intentionally empty: Micromath proves its own
  ; clausification of the source SMT2 statement.
  (cnf)
  (conflicts
    (conflict-lra ((<= (+ x y) 0) 1) ((< 2 x) 1) ((<= 0 y) 1))
    (conflict-lra ((<= (+ x y) 1) 1) ((< 2 x) 1) ((<= 0 y) 1))))
