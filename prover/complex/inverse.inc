/* The coordinate computation is used once. Subsequent inverse identities
 * will use uniqueness in the already established complex algebra. */
static Theorem norm_normalized(Symbol x) {
  Symbol norm=require_complex_norm_squared(state),to=require_to_real(state),mul=require_real_mul(state),add=require_real_add(state);
  Symbol a=unary(require_complex_real_part(state),x),b=unary(require_complex_imag_part(state),x);
  Theorem def=opened(norm,x,x),t=proof_diagonal_congruence(to,def);
  t=chain(t,real_operation_normalized(state,add,term(mul,a,a),term(mul,b,b)));
  return chain(t,proof_symm(def));
}
static Theorem multiply_inverse(void) {
  coordinate_prepare();fol_prove_unary(require_complex_norm_squared(state));fol_prove_unary(require_complex_inv(state));fol_prove_unary(require_real_inv(state));
  Symbol mul=require_complex_mul(state),inv=require_complex_inv(state),rm=require_real_mul(state),ri=require_real_inv(state),pair=require_complex_pair(state),norm=require_complex_norm_squared(state),to=require_to_real(state),zero=boolean.False,one=boolean.True;
  Symbol v=unary(norm,X),iv=unary(ri,v),a=unary(require_complex_real_part(state),X),b=unary(require_complex_imag_part(state),X);
  Symbol atoms[]={a,b,iv};Theorem normal[]={coordinate_normalized(false,X),coordinate_normalized(true,X),real_operation_normalized(state,ri,v,v)};
  Theorem expanded=expand_complex(mul,X,unary(inv,X));ThmBody coords=application(get_thm(expanded)->f,pair);
  Theorem product=proof_congruence(rm,opened(norm,X,X),proof_refl(iv));
  Theorem first=real_polynomial_equal(state,coords.x,get_thm(product)->f,3,atoms,normal);
  first=chain(first,proof_symm(product));first=chain(first,real_equation(state,"real-mul-inverse",v,v));
  Symbol c=eq_value(v,zero);
  first=chain(first,ite_rewrite(proof_congruence(equality_axioms.Eq,norm_normalized(X),proof_refl(zero)),proof_refl(zero),proof_refl(one)));
  Theorem second=real_polynomial_equal(state,coords.y,zero,3,atoms,normal);
  Theorem t=chain(expanded,proof_congruence(pair,first,second));
  Symbol result=ite(c,zero,one);
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",result,result)));
  t=chain(t,fol_ite_argument(to,c,zero,one,zero,false));
  t=chain(t,ite_rewrite(proof_refl(c),real_zero_normalized(),real_one_normalized(state)));
  t=chain(t,ite_rewrite(exact_truth(cpx_fact("cpx-norm-zero",X,X)),proof_refl(zero),proof_refl(one)));
  return eq_introduce(t);
}
static Theorem mul_normalized_first_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol mul=require_complex_mul(state),rm=require_real_mul(state),sub=require_real_sub(state),add=require_real_add(state),pair=require_complex_pair(state),re=require_complex_real_part(state),im=require_complex_imag_part(state),to=require_to_cpx(state);
  Theorem ar=projection_normalized(re,a),ai=projection_normalized(im,a);
  Symbol br=unary(re,b),bi=unary(im,b);
  Theorem first=proof_congruence(sub,proof_congruence(rm,ar,proof_refl(br)),proof_congruence(rm,ai,proof_refl(bi)));
  Theorem second=proof_congruence(add,proof_congruence(rm,ar,proof_refl(bi)),proof_congruence(rm,ai,proof_refl(br)));
  Theorem t=chain(opened(mul,unary(to,a),b),proof_congruence(pair,first,second));
  return chain(t,proof_symm(opened(mul,a,b)));
}
static Theorem mul_normalized_first(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="complex multiplication normalized first.v1",.arity=3,.equation=true,.derive=mul_normalized_first_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem inverse_normalized_schema(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol op=require_complex_inv(state),to=require_to_cpx(state),norm=require_complex_norm_squared(state),mul=require_real_mul(state),add=require_real_add(state),div=require_real_div(state),neg=require_real_neg(state),pair=require_complex_pair(state),re=require_complex_real_part(state),im=require_complex_imag_part(state),ta=unary(to,a);
  Theorem ar=projection_normalized(re,a),ai=projection_normalized(im,a);
  Theorem n=chain(opened(norm,ta,ta),proof_congruence(add,proof_congruence(mul,ar,ar),proof_congruence(mul,ai,ai)));
  n=chain(n,proof_symm(opened(norm,a,a)));
  Theorem first=proof_congruence(div,ar,n),second=proof_diagonal_congruence(neg,proof_congruence(div,ai,n));
  Theorem t=chain(opened(op,ta,ta),proof_congruence(pair,first,second));
  return chain(t,proof_symm(opened(op,a,a)));
}
static Theorem inverse_normalized(Symbol a) {
  const ProofRecipe r={.library=true,.name="complex inverse ignores normalization.v1",.arity=3,.equation=true,.derive=inverse_normalized_schema};
  return proof_recipe_apply(&r,a,Y,Y);
}
static Theorem closed_normalized(Symbol value,const char *law,Symbol a,Symbol b) {
  return exact_truth(logic_close(use("cpx-normalize",value,value,logic_from_truth(boolean.True,cpx_fact(law,a,b)))));
}
static Theorem unit_product_nonzero_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol mul=require_complex_mul(state),to=require_to_cpx(state),zero=boolean.False,one=boolean.True;
  Symbol g=eq_value(term(mul,a,b),one),z=eq_value(unary(to,a),zero),h=term(boolean.And,g,z);
  Theorem t=equal_chain(exact_under(h,proof_symm(mul_normalized_first(a,b))),fol_object_congruence(logic_extract(h,z),term(mul,context.Bvar0,ctx_lift(b))));
  Theorem vanish=chain(exact_truth(cpx_fact("cpx-mul-comm",zero,b)),exact_truth(cpx_fact("cpx-mul-zero",b,b)));
  t=equal_chain(t,exact_under(h,vanish));t=equal_chain(logic_eq_symmetry(logic_extract(h,g)),t);
  Theorem impossible=logic_eq_rewrite(logic_from_truth(h,proof_refl(one)),t);
  impossible=logic_curry(impossible);
  Theorem negate=chain(proof_expand(boolean.Impl,z,zero),bool_or_false(unary(boolean.Not,z)));
  return logic_rewrite(impossible,negate);
}
static Theorem unit_product_nonzero(Symbol a,Symbol b,Theorem unit) {
  const ProofRecipe r={.library=true,.name="complex unit product nonzero.v1",.arity=3,.derive=unit_product_nonzero_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);return bool_implication_transitive(matched(unit,get_thm(law)->x),law);
}
static Theorem inverse_unique_schema(Symbol a,Symbol b,Symbol c) {
  Symbol mul=require_complex_mul(state),one=boolean.True;
  Symbol g=term(boolean.And,eq_value(term(mul,a,b),one),eq_value(term(mul,a,c),one));
  Theorem first=logic_and_left(logic_assume(g)),second=logic_and_right(logic_assume(g));
  Theorem t=exact_under(g,proof_symm(exact_truth(cpx_fact("cpx-mul-one",b,b))));
  t=equal_chain(t,fol_object_congruence(logic_eq_symmetry(second),term(mul,ctx_lift(b),context.Bvar0)));
  t=equal_chain(t,exact_under(g,proof_symm(exact_truth(cpx_fact("cpx-mul-assoc",term(boolean.Pair,b,a),c)))));
  Theorem flip=equal_chain(exact_under(g,exact_truth(cpx_fact("cpx-mul-comm",b,a))),first);
  t=equal_chain(t,fol_object_congruence(flip,term(mul,context.Bvar0,ctx_lift(c))));
  Theorem end=chain(exact_truth(cpx_fact("cpx-mul-comm",one,c)),exact_truth(cpx_fact("cpx-mul-one",c,c)));
  return equal_chain(t,exact_under(g,end));
}
static Theorem inverse_unique(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem ac) {
  const ProofRecipe r={.library=true,.name="complex inverse unique.v1",.arity=3,.derive=inverse_unique_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c),facts=bool_implications_conjoin(ab,ac);
  return bool_implication_transitive(matched(facts,get_thm(law)->x),law);
}
static Theorem inverse_unit(Symbol a,Theorem nonzero) {
  Symbol z=eq_value(unary(require_to_cpx(state),a),boolean.False),g=get_thm(nonzero)->x;
  Theorem t=exact_under(g,exact_truth(cpx_fact("cpx-mul-inverse",a,a)));
  return equal_chain(t,selected_under(z,boolean.False,boolean.True,nonzero,false));
}
static Theorem inverse_involution(void) {
  coordinate_prepare();
  const char *deps[]={"cpx-mul-inverse","cpx-inverse-zero","cpx-mul-one","cpx-mul-zero","cpx-mul-comm","cpx-mul-assoc","cpx-inv-valid","cpx-normalize"};
  for(unsigned i=0;i<8;++i)require_complex_theorem(state,complex_challenge(deps[i]));
  Symbol inv=require_complex_inv(state),to=require_to_cpx(state),mul=require_complex_mul(state),x=X,ix=unary(inv,x),iix=unary(inv,ix),z=eq_value(unary(to,x),boolean.False);
  inverse_normalized(x);mul_normalized_first(x,Y);
  Symbol ops[]={inv,to,mul};FolFold folds[3];for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem branches[2];Symbol g=term(boolean.And,boolean.True,z);
  Theorem v=equal_chain(exact_under(g,proof_symm(inverse_normalized(x))),fol_object_congruence(logic_extract(g,z),unary(inv,context.Bvar0)));
  v=equal_chain(v,exact_under(g,exact_truth(cpx_fact("cpx-inverse-zero",X,Y))));
  branches[0]=equal_chain(fol_object_congruence(v,unary(inv,context.Bvar0)),exact_under(g,exact_truth(cpx_fact("cpx-inverse-zero",X,Y))));
  branches[0]=equal_chain(branches[0],logic_eq_symmetry(logic_extract(g,z)));
  g=term(boolean.And,boolean.True,unary(boolean.Not,z));
  Theorem unit=inverse_unit(x,logic_extract(g,unary(boolean.Not,z)));
  Theorem reverse=equal_chain(exact_under(g,exact_truth(cpx_fact("cpx-mul-comm",ix,x))),unit);
  Theorem nonzero=unit_product_nonzero(ix,x,reverse),other=inverse_unit(ix,nonzero);
  branches[1]=inverse_unique(ix,iix,x,other,reverse);
  branches[1]=equal_chain(exact_under(g,proof_symm(closed_normalized(iix,"cpx-inv-valid",ix,ix))),branches[1]);
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(z))),branches[0],branches[1]));
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem normalize_real(Symbol a) {
  Symbol value=unary(require_to_real(state),a);
  return exact_truth(logic_close(use("cpx-normalize",value,value,logic_from_truth(boolean.True,cpx_fact("cpx-real",a,a)))));
}
static Theorem real_inverse_complex_normalized(Symbol x) {
  Symbol ri=require_real_inv(state),cpx=require_to_cpx(state),v=unary(ri,x);
  Theorem t=proof_diagonal_congruence(cpx,proof_symm(real_operation_normalized(state,ri,x,x)));
  t=chain(t,normalize_real(v));
  t=chain(t,real_operation_normalized(state,ri,x,x));return t;
}
static Theorem inverse_real(void) {
  const char *deps[]={"cpx-mul-inverse","cpx-mul-real","cpx-mul-one","cpx-mul-assoc","cpx-mul-comm","cpx-inverse-zero","cpx-inv-valid","cpx-real","cpx-normalize"};
  for(unsigned i=0;i<9;++i)require_complex_theorem(state,complex_challenge(deps[i]));
  require_real_theorem(state,real_challenge("real-mul-inverse"));require_real_theorem(state,real_challenge("real-inverse-zero"));
  Symbol inv=require_complex_inv(state),to=require_to_real(state),ri=require_real_inv(state),mul=require_complex_mul(state),a=unary(to,X),b=unary(ri,X),ia=unary(inv,a),zero=boolean.False,one=boolean.True,z=eq_value(a,zero);
  Theorem an=normalize_real(X),bn=real_inverse_complex_normalized(X),in=closed_normalized(ia,"cpx-inv-valid",a,a);
  Theorem rn=real_operation_normalized(state,ri,X,X),ignore=real_inverse_input_normalized(state,X);
  Symbol ops[]={inv,to,ri,mul,require_to_cpx(state),require_real_mul(state)};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem branches[2];Symbol g=term(boolean.And,boolean.True,z);
  Theorem left=fol_object_congruence(logic_extract(g,z),unary(inv,context.Bvar0));
  left=equal_chain(left,exact_under(g,exact_truth(cpx_fact("cpx-inverse-zero",X,Y))));
  Theorem right=equal_chain(exact_under(g,proof_symm(ignore)),fol_object_congruence(logic_extract(g,z),unary(ri,context.Bvar0)));
  right=equal_chain(right,exact_under(g,real_equation(state,"real-inverse-zero",X,Y)));
  branches[0]=equal_chain(left,logic_eq_symmetry(right));
  g=term(boolean.And,boolean.True,unary(boolean.Not,z));
  Theorem nonzero=logic_rewrite_reverse(logic_extract(g,unary(boolean.Not,z)),proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,an,proof_refl(zero))));
  Theorem first=inverse_unit(a,nonzero);
  Theorem t=proof_congruence(mul,proof_refl(a),proof_symm(rn));
  t=chain(t,exact_truth(cpx_fact("cpx-mul-real",X,b)));
  t=chain(t,real_equation(state,"real-mul-inverse",X,X));
  Theorem second=equal_chain(exact_under(g,t),selected_under(z,zero,one,logic_extract(g,unary(boolean.Not,z)),false));
  branches[1]=inverse_unique(a,ia,b,first,second);
  branches[1]=equal_chain(exact_under(g,proof_symm(in)),branches[1]);branches[1]=equal_chain(branches[1],exact_under(g,bn));
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(z))),branches[0],branches[1]));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem div_real(void) {
  Symbol op=require_complex_div(state),mul=require_complex_mul(state),to=require_to_real(state),ri=require_real_inv(state),a=unary(to,X),b=unary(to,Y),ib=unary(ri,Y);
  Theorem t=opened(op,a,b);
  t=chain(t,proof_congruence(mul,proof_refl(a),exact_truth(cpx_fact("cpx-inv-real",Y,Y))));
  t=chain(t,proof_congruence(mul,proof_refl(a),proof_symm(real_operation_normalized(state,ri,Y,Y))));
  t=chain(t,exact_truth(cpx_fact("cpx-mul-real",X,ib)));
  return eq_introduce(chain(t,proof_symm(opened(require_real_div(state),X,Y))));
}
