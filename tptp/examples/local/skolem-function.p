% Status : Unsatisfiable
% Local example: a witness depending on a universally quantified parameter.
fof(witness,axiom,![X]:?[Y]:r(X,Y)).
fof(impossible,axiom,![Y]:~r(a,Y)).
