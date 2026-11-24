/* Retraction and coordinate reconstruction. Arithmetic proofs use these
 * interfaces and never inspect the real/tagged representation. */
static Theorem real_use(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem t=real_fact(name,a,b);ThmBody d=application(get_thm(t)->f,boolean.Impl);
  return bool_implication_transitive(matched(premise,d.x),proof_as_application(t,boolean.Impl,d.x,d.y));
}
static Theorem selected_under(Symbol c,Symbol a,Symbol b,Theorem condition,bool yes) {
  Theorem law=selection(yes?c:unary(boolean.Not,c),yes?a:b,yes?b:a);
  if(!yes) {
    Theorem swap=proof_congruence(equality_axioms.Eq,ite_swap(c,b,a),proof_refl(b));
    law=logic_rewrite(matched(law,get_thm(swap)->out),swap);
  }
  return bool_implication_transitive(matched(condition,get_thm(law)->x),law);
}
static Theorem pair_of_reals(Symbol a,Symbol b,Theorem ra,Theorem rb) {
  Symbol pair=require_complex_pair(state),k=require_kuratowski_pair(state),reals=require_real_set(state),g=get_thm(ra)->x;
  Theorem na=real_use("real-normalize",a,a,ra),nb=real_use("real-normalize",b,b,rb);
  Theorem condition=logic_eq_congruence(equality_axioms.Eq,nb,exact_under(g,proof_refl(boolean.False)));
  Theorem tag=binary_equality(k,na,nb);
  tag=fol_object_congruence(tag,term(k,ctx_lift(reals),context.Bvar0));
  Theorem branches=logic_eq_congruence(boolean.Pair,na,tag);
  Theorem body=logic_eq_congruence(conditional.Ite,condition,branches);
  return equal_chain(exact_under(g,opened(pair,a,b)),body);
}
static Theorem valid_roundtrip_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  const char *deps[]={"cpx-normalize","cpx-pair-zero"};
  for(unsigned i=0;i<2;++i)require_complex_theorem(state,complex_challenge(deps[i]));
  require_real_theorem(state,real_challenge("real-normalize"));
  require_real_theorem(state,real_challenge("real-set-membership"));
  require_real_theorem(state,real_challenge("set-tag-outside"));
  require_rational_theorem(state,rational_challenge("kuratowski-unpair"));
  Symbol pair=require_complex_pair(state),re=require_complex_real_part(state),im=require_complex_imag_part(state),cpx=require_complex(state),real=require_real(state),payload=require_complex_payload(state),k=require_kuratowski_pair(state);
  Symbol ops[]={pair,re,im,cpx,real,payload,k,require_to_real(state),require_to_cpx(state)};FolFold folds[9];
  for(unsigned i=0;i<9;++i){if(i!=0 && i!=6)fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol g=unary(cpx,x),rx=unary(re,x),ix=unary(im,x),a=unary(boolean.P0,unary(payload,x)),b=unary(boolean.P1,unary(payload,x));
  Theorem def=opened(cpx,x,x),cases=logic_rewrite(logic_assume(g),def);ThmBody disjunction=application(get_thm(def)->f,boolean.Or);
  Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,i?disjunction.y:disjunction.x);
    Theorem first,second,result;
    if(!i) {
      Theorem valid=logic_extract(h,g),condition=logic_extract(h,disjunction.x);
      first=equal_chain(projection_when_valid(false,x,valid),selected_under(unary(real,x),x,a,condition,true));
      second=equal_chain(projection_when_valid(true,x,valid),selected_under(unary(real,x),boolean.False,b,condition,true));
      result=binary_equality(pair,first,second);
      result=equal_chain(result,exact_under(h,exact_truth(cpx_fact("cpx-pair-zero",x,x))));
      result=equal_chain(result,real_use("real-normalize",x,x,condition));
    } else {
      Theorem ra=logic_extract(h,unary(real,a)),rb=logic_extract(h,unary(real,b));
      Theorem nz=logic_extract(h,unary(boolean.Not,term(equality_axioms.Eq,b,boolean.False)));
      Symbol tag=term(k,require_real_set(state),term(k,a,b));
      Theorem same=logic_extract(h,term(equality_axioms.Eq,x,tag));
      first=equal_chain(fol_object_congruence(same,unary(re,context.Bvar0)),tagged_projection(false,a,b,ra,rb,nz));
      second=equal_chain(fol_object_congruence(same,unary(im,context.Bvar0)),tagged_projection(true,a,b,ra,rb,nz));
      result=binary_equality(pair,first,second);
      result=equal_chain(result,pair_of_reals(a,b,ra,rb));
      result=equal_chain(result,selected_under(term(equality_axioms.Eq,b,boolean.False),a,tag,nz,false));
      result=equal_chain(result,logic_eq_symmetry(same));
    }
    branches[i]=matched(result,term(equality_axioms.Eq,term(pair,rx,ix),x));
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);
  for(int i=8;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem valid_roundtrip(Symbol x,Theorem valid) {
  const ProofRecipe r={.library=true,.name="complex valid coordinate reconstruction.v1",.arity=3,.derive=valid_roundtrip_schema};
  Theorem law=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(valid,get_thm(law)->x),law);
}
static Theorem projection_normalized_schema(Symbol op,Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;bool imaginary=op==require_complex_imag_part(state);
  Symbol to=require_to_cpx(state),real=require_real(state),payload=require_complex_payload(state),p=imaginary?boolean.P1:boolean.P0,v=unary(to,x);
  Theorem normal=exact_truth(cpx_fact("cpx-normalize-idempotent",x,x));
  Theorem condition=proof_diagonal_congruence(real,normal);
  Theorem coordinate=proof_diagonal_congruence(p,proof_diagonal_congruence(payload,normal));
  Theorem branches=proof_congruence(boolean.Pair,imaginary?proof_refl(boolean.False):normal,coordinate);
  Theorem t=chain(opened(op,v,v),proof_congruence(conditional.Ite,condition,branches));
  return chain(t,proof_symm(opened(op,x,x)));
}
static Theorem projection_normalized(Symbol op,Symbol x) {
  const ProofRecipe r={.library=true,.name="complex projection ignores normalization.v1",.arity=3,.parameter=op,.equation=true,.derive_for=projection_normalized_schema};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem pair_roundtrip(void) {
  Symbol pair=require_complex_pair(state),re=require_complex_real_part(state),im=require_complex_imag_part(state),v=unary(require_to_cpx(state),X);
  Theorem result=exact_truth(logic_close(valid_roundtrip(v,logic_from_truth(boolean.True,cpx_fact("cpx-normalize-valid",X,X)))));
  Theorem projections=proof_congruence(pair,projection_normalized(re,X),projection_normalized(im,X));
  return eq_introduce(chain(proof_symm(projections),result));
}

/* Pair construction observes only normalized real coordinates. */
static Theorem pair_input_normalized_schema(Symbol coordinate,Symbol a,Symbol b,Symbol unused) {
  (void)unused;bool second=coordinate==boolean.P1;
  Symbol to=require_to_real(state),pair=require_complex_pair(state),k=require_kuratowski_pair(state),reals=require_real_set(state),na=unary(to,a),nb=unary(to,b);
  Theorem normal=exact_truth(real_fact("real-normalize-idempotent",second?b:a,second?b:a));
  Theorem left=second?proof_refl(na):normal,right=second?normal:proof_refl(nb);
  Theorem condition=proof_congruence(equality_axioms.Eq,right,proof_refl(boolean.False));
  Theorem tag=proof_congruence(k,proof_refl(reals),proof_congruence(k,left,right));
  Theorem body=proof_congruence(conditional.Ite,condition,proof_congruence(boolean.Pair,left,tag));
  return chain(chain(opened(pair,second?a:na,second?nb:b),body),proof_symm(opened(pair,a,b)));
}
static Theorem pair_input_normalized(Symbol a,Symbol b,bool second) {
  const ProofRecipe recipe={.library=true,.name="complex pair input normalization.v1",.arity=3,.parameter=second?boolean.P1:boolean.P0,.equation=true,.derive_for=pair_input_normalized_schema};
  return proof_recipe_apply(&recipe,a,b,Y);
}
