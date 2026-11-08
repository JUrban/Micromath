% Status : Theorem
% Local example: first-order preprocessing without Skolemization.
fof(a,axiom,![X]:(p(X)=>q(X))).
fof(b,axiom,p(a)).
fof(goal,conjecture,q(a)).
