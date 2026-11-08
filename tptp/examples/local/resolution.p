% Status : Unsatisfiable
% Local example: instantiate a clause and resolve twice.
cnf(a,axiom,p(a)).
cnf(b,axiom,(~p(X)|q(f(X)))).
cnf(c,axiom,~q(f(a))).
