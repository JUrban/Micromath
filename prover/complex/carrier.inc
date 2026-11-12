/* The carrier is exactly the image of pairs of real coordinates. */
static Theorem carrier_membership(void) {
  const char *deps[]={"cpx-pair-valid","cpx-pair-roundtrip","cpx-normalize","cpx-real-valid","cpx-imag-valid"};
  for(unsigned i=0;i<5;++i)require_complex_theorem(state,complex_challenge(deps[i]));
  require_real_theorem(state,real_challenge("real-set-membership"));
  Symbol carrier=require_complex_set(state),reals=require_real_set(state),pair=require_complex_pair(state),cpx=require_complex(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  fol_prove_constant(carrier);coordinate_prepare();
  Symbol domain=term(sets.CartProd,reals,reals),body=term(pair,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
  Symbol ops[]={pair,cpx,re,im,require_to_cpx(state)};FolFold folds[5];
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem membership=chain(proof_congruence(sets.In,proof_refl(X),opened(carrier,X,Y)),set_image_membership(X,domain,body));
  Symbol g=set_in(X,carrier),r=unary(cpx,X),ex=get_thm(membership)->f,w=fol_witness(ex,true);
  Theorem witness=fol_exists_eliminate(logic_rewrite(logic_assume(g),membership)),equality=logic_and_right(witness);
  Symbol a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  equality=matched(equality,eq_value(X,term(pair,a,b)));
  Theorem valid=logic_from_truth(g,cpx_fact("cpx-pair-valid",a,b));
  Theorem change=fol_object_congruence(logic_eq_symmetry(equality),unary(cpx,context.Bvar0));
  ThmBody ends=application(get_thm(change)->y,equality_axioms.Eq);
  Theorem forward=matched(logic_eq_rewrite(matched(valid,ends.x),change),r);
  a=unary(re,X);b=unary(im,X);Symbol value=term(boolean.Pair,a,b);
  Theorem ma=logic_rewrite_reverse(logic_from_truth(r,cpx_fact("cpx-real-valid",X,X)),exact_truth(real_fact("real-set-membership",a,a)));
  Theorem mb=logic_rewrite_reverse(logic_from_truth(r,cpx_fact("cpx-imag-valid",X,X)),exact_truth(real_fact("real-set-membership",b,b)));
  Theorem product=set_product_membership(value,reals,reals);
  Theorem shape=exact_under(r,proof_refl(value));
  Theorem parts=bool_implications_conjoin(shape,bool_implications_conjoin(ma,mb));
  Theorem member=logic_rewrite_reverse(matched(parts,get_thm(product)->f),product);
  Theorem endpoint=equal_chain(exact_under(r,exact_truth(cpx_fact("cpx-pair-roundtrip",X,X))),use("cpx-normalize",X,X,logic_assume(r)));
  endpoint=logic_eq_symmetry(endpoint);
  Theorem backward=fol_exists_intro(ex,value,bool_implications_conjoin(member,endpoint));
  backward=logic_rewrite_reverse(backward,membership);
  Theorem result=eq_introduce(bool_implies_antisymm(forward,backward));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
/* Encoding a complex number uses only its real coordinates and Kuratowski
 * pairs. Therefore any universe containing the real carrier contains it. */
static Theorem carrier_in_universe(void) {
  Symbol u=definition_universe_one(state),index=boolean.True,reals=require_real_set(state),carrier=require_complex_set(state),pair=require_complex_pair(state);
  const char *deps[]={"univ-transitive","univ-upair","univ-pair","univ-image","univ-iunion"};
  for(unsigned i=0;i<5;++i)require_universe_theorem(state,universe_challenge(deps[i]));
  require_real_theorem(state,real_challenge("real-set-in-universe"));require_real_theorem(state,real_challenge("real-set-membership"));
  fol_prove_constant(carrier);fol_prove_constant(reals);coordinate_prepare();
  Symbol domain=term(sets.CartProd,reals,reals),body=term(pair,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
  Theorem rm=logic_from_truth(boolean.True,real_fact("real-set-in-universe",X,Y));
  Theorem dm=universe_product_member(state,index,reals,reals,rm,rm);
  Symbol folded[]={pair,require_kuratowski_pair(state),require_universe_index(state),require_to_real(state),require_real(state)};
  FolFold folds[5];for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(folded[i]);fol_fold_begin(folds+i,folded[i]);}
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(domain)),set_in(body,ctx_lift(u)));
  Symbol x=fol_witness(every,false),g=term(boolean.And,boolean.True,set_in(x,domain)),a=unary(boolean.P0,x),b=unary(boolean.P1,x);
  Theorem coords=logic_and_right(logic_rewrite(logic_extract(g,set_in(x,domain)),set_product_membership(x,reals,reals)));
  Theorem ar=logic_and_left(coords),br=logic_and_right(coords);
  Theorem am=universe_transitive_member(state,index,reals,a,logic_weaken(g,rm),ar);
  Theorem bm=universe_transitive_member(state,index,reals,b,logic_weaken(g,rm),br);
  Theorem at=logic_rewrite(ar,exact_truth(real_fact("real-set-membership",a,a))),bt=logic_rewrite(br,exact_truth(real_fact("real-set-membership",b,b)));
  Theorem an=real_use("real-normalize",a,a,at),bn=real_use("real-normalize",b,b,bt);
  Theorem def=equal_chain(exact_under(g,opened(pair,a,b)),binary_equality(conditional.Ite,
    logic_eq_congruence(equality_axioms.Eq,bn,exact_under(g,proof_refl(boolean.False))),
    logic_eq_congruence(boolean.Pair,an,binary_equality(require_kuratowski_pair(state),exact_under(g,proof_refl(reals)),binary_equality(require_kuratowski_pair(state),an,bn)))));
  Symbol tag=term(require_kuratowski_pair(state),reals,term(require_kuratowski_pair(state),a,b)),c=eq_value(b,boolean.False);
  Theorem km=universe_kuratowski_member(state,index,a,b,am,bm);
  km=universe_kuratowski_member(state,index,reals,term(require_kuratowski_pair(state),a,b),logic_weaken(g,rm),km);
  Theorem branches[2];Symbol conditions[]={c,unary(boolean.Not,c)};Theorem values[]={am,km};
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,conditions[i]);
    Theorem selected=selected_under(c,a,tag,logic_extract(h,conditions[i]),!i);
    Theorem result=equal_chain(logic_weaken(h,def),selected);
    Theorem change=fol_object_congruence(logic_eq_symmetry(result),set_in(context.Bvar0,ctx_lift(u)));
    ThmBody ends=application(get_thm(change)->y,equality_axioms.Eq);
    branches[i]=logic_eq_rewrite(matched(logic_weaken(h,values[i]),ends.x),change);
  }
  Theorem member=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(c))),branches[0],branches[1]);
  Theorem all=fol_all_intro(every,logic_curry(member));
  Theorem image=universe_apply(state,"univ-image",term(boolean.Pair,domain,body),index,bool_implications_conjoin(dm,all));
  Theorem opening=proof_congruence(sets.In,opened(carrier,X,Y),proof_refl(u));
  Theorem result=logic_close(logic_rewrite_reverse(matched(image,get_thm(opening)->f),opening));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
