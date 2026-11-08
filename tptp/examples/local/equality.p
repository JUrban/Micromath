% Status : Unsatisfiable
% Local example: rewriting through repeated function applications.
cnf(a,axiom,c=f(c)).
cnf(b,axiom,f(f(f(c)))!=c).
