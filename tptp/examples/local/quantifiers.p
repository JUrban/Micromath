% Status : Theorem
% Local example: existential witness and existential conjecture.
fof(a,axiom,?[X]:p(X)).
fof(b,axiom,![X]:(p(X)=>q(f(X)))).
fof(goal,conjecture,?[Y]:q(Y)).
