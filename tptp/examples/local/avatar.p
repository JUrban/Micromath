% Status : Unsatisfiable
% Local example: enable AVATAR to exercise propositional splitting.
cnf(a,axiom,(p(a)|q(b))).
cnf(b,axiom,(~p(a)|q(b))).
cnf(c,axiom,(p(a)|~q(b))).
cnf(d,axiom,(~p(a)|~q(b))).
