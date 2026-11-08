% Boolean expansion inside a universally quantified FOF premise.
fof(rule, axiom, ! [X] : ((p(X) <=> q(X)) & (q(X) => r(X)))).
fof(start, axiom, p(a)).
fof(goal, conjecture, r(a)).
