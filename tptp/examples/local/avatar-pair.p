% Status : Unsatisfiable
cnf(a,axiom,p(X,Y) | p(Y,X) | q(Z)).
cnf(b,axiom,~p(X,Y) | q(Z)).
cnf(c,axiom,p(X,Y) | p(Y,X) | ~q(Z)).
cnf(d,axiom,~p(X,Y) | ~q(Z)).
