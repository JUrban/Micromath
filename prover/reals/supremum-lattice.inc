/* Maximum is the finite supremum; minimum and its algebra are its negation
 * dual. In particular no minimum theorem is needed to establish maximum. */
static Theorem maximum_normalized(Symbol a,Symbol b) {
  Symbol max=require_real_max(state),sup=require_real_sup(state),to=require_to_real(state);
  Theorem t=opened(max,unary(to,a),unary(to,b));
  Theorem args=proof_congruence(sets.Upair,real_exact("real-normalize-idempotent",a,a),real_exact("real-normalize-idempotent",b,b));
  return real_chain(real_chain(t,proof_diagonal_congruence(sup,args)),proof_symm(opened(max,a,b)));
}
static Theorem decoded_maximum(Symbol a,Symbol b) {
  Symbol cut=require_real_cut(state),ca=unary(cut,a),cb=unary(cut,b),both=set_union2(ca,cb);
  Theorem types=bool_implications_conjoin(logic_from_truth(boolean.True,real_fact("real-cut-valid",a,a)),logic_from_truth(boolean.True,real_fact("real-cut-valid",b,b)));
  Theorem valid=real_use("cut-union-valid",ca,cb,types);
  Theorem t=proof_diagonal_congruence(cut,maximum_cut_encoding(a,b));
  return real_chain(t,exact_truth(logic_close(real_use("real-cut-encode",both,both,valid))));
}
static Theorem max_associative(void) {
  Symbol op=require_real_max(state),cut=require_real_cut(state),enc=require_real_encode(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y;
  Theorem ab=decoded_maximum(a,b),bc=decoded_maximum(b,c);
  Theorem t=maximum_cut_encoding(term(op,a,b),c);
  t=real_chain(t,proof_diagonal_congruence(enc,proof_congruence(sets.Union2,ab,proof_refl(unary(cut,c)))));
  t=real_chain(t,proof_diagonal_congruence(enc,set_lattice_associative(true,unary(cut,a),unary(cut,b),unary(cut,c))));
  t=real_chain(t,proof_diagonal_congruence(enc,proof_congruence(sets.Union2,proof_refl(unary(cut,a)),proof_symm(bc))));
  return eq_introduce(real_chain(t,proof_symm(maximum_cut_encoding(a,term(op,b,c)))));
}
static Theorem min_comm(void) {
  Symbol op=require_real_min(state),neg=require_real_neg(state);
  Theorem t=opened(op,X,Y);
  t=real_chain(t,proof_diagonal_congruence(neg,real_exact("real-max-comm",unary(neg,X),unary(neg,Y))));
  return eq_introduce(real_chain(t,proof_symm(opened(op,Y,X))));
}
static Theorem min_idempotent(void) {
  Symbol min=require_real_min(state),neg=require_real_neg(state),nx=unary(neg,X);
  Theorem t=opened(min,X,X);
  t=real_chain(t,proof_diagonal_congruence(neg,real_exact("real-max-idempotent",nx,nx)));
  t=real_chain(t,real_neg_normalized(nx));
  return eq_introduce(real_chain(t,real_negation_involution(X)));
}
static Theorem neg_minimum_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol min=require_real_min(state),neg=require_real_neg(state),max=require_real_max(state),na=unary(neg,a),nb=unary(neg,b);
  Theorem t=proof_diagonal_congruence(neg,opened(min,a,b));
  t=real_chain(t,real_negation_involution(term(max,na,nb)));
  return real_chain(t,real_closed_normalized(max,na,nb));
}
static Theorem neg_minimum(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real negation of dual minimum.v1",.arity=3,.equation=true,.derive=neg_minimum_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem min_associative(void) {
  Symbol op=require_real_min(state),max=require_real_max(state),neg=require_real_neg(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y,na=unary(neg,a),nb=unary(neg,b),nc=unary(neg,c);
  Theorem t=opened(op,term(op,a,b),c);
  t=real_chain(t,proof_diagonal_congruence(neg,proof_congruence(max,neg_minimum(a,b),proof_refl(nc))));
  t=real_chain(t,proof_diagonal_congruence(neg,real_exact("real-max-assoc",term(boolean.Pair,na,nb),nc)));
  t=real_chain(t,proof_diagonal_congruence(neg,proof_congruence(max,proof_refl(na),proof_symm(neg_minimum(b,c)))));
  return eq_introduce(real_chain(t,proof_symm(opened(op,a,term(op,b,c)))));
}
static Theorem maximum_duality(void) {
  Symbol min=require_real_min(state),max=require_real_max(state),neg=require_real_neg(state),na=unary(neg,X),nb=unary(neg,Y);
  Theorem t=proof_diagonal_congruence(neg,opened(min,na,nb));
  Symbol nnx=unary(neg,na),nny=unary(neg,nb);
  t=real_chain(t,real_negation_involution(term(max,nnx,nny)));
  t=real_chain(t,real_closed_normalized(max,nnx,nny));
  t=real_chain(t,proof_congruence(max,real_negation_involution(X),real_negation_involution(Y)));
  t=real_chain(t,maximum_normalized(X,Y));
  return eq_introduce(proof_symm(t));
}
static Theorem minimum_selected_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol min=require_real_min(state),max=require_real_max(state),neg=require_real_neg(state),le=require_real_le(state);
  Symbol ops[]={min,max,neg,require_to_real(state)};FolFold folds[4];
  fol_prove_unary(neg);
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol na=unary(neg,a),nb=unary(neg,b),g=term(le,a,b);
  Theorem reverse=real_negation_order(a,b,logic_assume(g));
  Theorem selected=logic_rewrite(reverse,opened(le,nb,na));
  selected=equal_chain(exact_under(g,real_exact("real-max-comm",na,nb)),selected);
  Theorem t=equal_chain(exact_under(g,opened(min,a,b)),unary_equality(neg,selected));
  t=equal_chain(t,exact_under(g,real_neg_normalized(na)));
  t=equal_chain(t,exact_under(g,real_negation_involution(a)));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
static Theorem minimum_selected(Symbol a,Symbol b,Theorem order) {
  /* Prepare outside the operation-folding scope used by callers. */
  const char *deps[]={"real-cut-valid","cut-neg-valid","real-cut-encode","real-encode-cut","real-max-comm"};
  for(unsigned i=0;i<5;++i)require_real_theorem(state,real_challenge(deps[i]));
  real_negation_involution(a);
  const ProofRecipe r={.library=true,.name="real dual minimum selected.v1",.arity=3,.derive=minimum_selected_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  return bool_implication_transitive(matched(order,get_thm(law)->x),law);
}
static Theorem order_minimum_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol min=require_real_min(state),neg=require_real_neg(state),max=require_real_max(state),le=require_real_le(state),to=require_to_real(state);
  Symbol na=unary(neg,a),nb=unary(neg,b),e=eq_value(term(min,a,b),unary(to,a));
  Theorem forward=minimum_selected(a,b,logic_assume(term(le,a,b)));
  Symbol ops[]={min,max,neg,to};FolFold folds[4];
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem backward=unary_equality(neg,logic_assume(e));
  backward=equal_chain(exact_under(e,proof_symm(neg_minimum(a,b))),backward);
  backward=equal_chain(backward,exact_under(e,real_neg_normalized(a)));
  backward=equal_chain(exact_under(e,real_exact("real-max-comm",nb,na)),backward);
  backward=equal_chain(backward,exact_under(e,proof_symm(real_closed_normalized(neg,a,a))));
  Theorem opening=opened(le,nb,na);
  backward=logic_rewrite_reverse(matched(backward,get_thm(opening)->f),opening);
  backward=logic_rewrite(backward,real_neg_order(b,a));
  Theorem result=bool_implies_antisymm(forward,backward);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem order_minimum(void) {
  const ProofRecipe r={.library=true,.name="real order dual minimum.v1",.arity=3,.equation=true,.derive=order_minimum_schema};
  return eq_introduce(proof_recipe_apply(&r,X,Y,Y));
}
