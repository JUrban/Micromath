% Status : Theorem
% Local TFF smoke test; typed input is beyond the initial FOF/CNF scope.
tff(s,type,s:$tType).
tff(a,type,a:s).
tff(f,type,f:s>s).
tff(p,type,p:s>$o).
tff(ax,axiom,![X:s]:f(X)=X).
tff(goal,conjecture,(p(a)=>p(f(a)))).
