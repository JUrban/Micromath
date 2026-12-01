/* Set permutation on A transported to the natural cardinality of A. */
typedef struct {
  Bijection carrier,permutation,mapped,coordinates;
  Symbol left,right;
} FiniteCarrierTransfers;

static Theorem fs_transfer_point(Symbol i,Theorem bound,void *opaque){
  FiniteCarrierTransfers *p=opaque;
  Symbol g=get_thm(bound)->x,b=context.Bvar0,sub=require_integer_sub(state),cast=require_to_int(state);
  Symbol outgoing=fun_apply(p->carrier.g,i),incoming=fun_apply(p->permutation.g,outgoing);
  Symbol reindexed=fun_apply(p->carrier.g,fun_apply(p->coordinates.g,i));
  Theorem first=fs_coordinate_readback(p->mapped,p->carrier,i,bound);
  Theorem second=fs_composed_value(p->carrier,p->permutation,i,bound);
  Theorem at=fs_chain(first,second);
  Symbol value=ctx_let(outgoing,Y),source=term(sub,ctx_let(incoming,Y),value),target=term(sub,ctx_let(reindexed,Y),value);
  Theorem equal=fol_object_congruence(logic_eq_symmetry(at),
    term(sub,ctx_let(b,fs_lift_body(Y)),ctx_lift(value)));
  Theorem left=fs_entry_value(i,p->left,unary(cast,source)),right=fs_entry_value(i,p->right,target);
  Theorem normalize=fs_exact(g,integer_normalized(state,source));
  return fs_chain(fs_chain(fs_chain(fs_exact(g,left),normalize),equal),fs_exact(g,proof_symm(right)));
}

static Theorem fs_transfers_proof(ThmBody rule){
  Symbol g=rule.x,A=fs_p0(X),n=fs_length(A),b=context.Bvar0;
  Symbol set_sum=require_integer_finite_set_sum(state),sum=require_integer_finite_sum(state);
  Theorem input=logic_assume(g),natural=fs_truth(g,fs_cardinal("nat-cardinality-natural",A,Y));
  Bijection carrier=fs_enum(A,n,logic_and_left(input));
  Bijection permutation=fs_bijection(A,A,fs_p1(X),logic_and_right(input));
  Bijection mapped=compose_bijections(carrier,permutation);
  Bijection coordinates=compose_bijections(mapped,fs_inverse(carrier));
  Symbol value=ctx_let(fun_apply(ctx_lift(carrier.g),b),fs_lift_body(Y));
  Theorem law=fs_arithmetic("integer-finite-sum-transfers",fs_pair(n,coordinates.g),value);
  Theorem transferred=fs_rule(law,bool_implications_conjoin(natural,coordinates.parts));
  ThmBody sides=fs_view(rule.y,equality_axioms.Eq),target=fs_view(sides.x,set_sum);
  Theorem expand=opened(set_sum,A,target.y);
  ThmBody output=fs_view(get_thm(transferred)->y,equality_axioms.Eq);
  FiniteCarrierTransfers p={carrier,permutation,mapped,coordinates,
    fs_view(get_thm(expand)->f,sum).y,fs_view(output.x,sum).y};
  Theorem agree=fs_agree(n,p.left,p.right,natural,fs_transfer_point,&p);
  return fs_chain(fs_chain(fs_exact(g,expand),agree),transferred);
}
