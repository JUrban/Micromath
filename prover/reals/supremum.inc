/* The supremum construction uses one union of the decoded cuts. Its
 * membership and bounding laws are shared by validity and both order laws. */
static Symbol cut_family(Symbol s) {
  return set_bigunion(set_image(s,unary(require_real_cut(state),context.Bvar0)));
}
static Theorem family_member_schema(Symbol z,Symbol s,Symbol unused) {
  (void)unused;Symbol body=unary(require_real_cut(state),context.Bvar0);
  Theorem t=proof_congruence(sets.In,proof_refl(z),set_bigunion_image(s,body));
  return real_chain(t,set_iunion_membership(z,s,body));
}
static Theorem family_member(Symbol z,Symbol s) {
  proof_recipes_add_constructor(require_real_cut(state));
  const ProofRecipe r={.library=true,.name="real cut family membership.v1",.arity=2,.equation=true,.derive=family_member_schema};
  return proof_recipe_apply(&r,z,s,Y);
}
typedef struct {Symbol value;Theorem index,member;} FamilyWitness;
static FamilyWitness family_eliminate(Symbol z,Symbol s,Theorem member) {
  Theorem law=family_member(z,s),ex=logic_rewrite(matched(member,get_thm(law)->out),law);
  Symbol w=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  return (FamilyWitness){w,logic_and_left(witness),logic_and_right(witness)};
}
static Theorem family_introduce(Symbol z,Symbol s,Symbol w,Theorem index,Theorem member) {
  Theorem law=family_member(z,s),ex=fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(index,member));
  return logic_rewrite_reverse(ex,law);
}
static Theorem family_contains_schema(Symbol s,Symbol x,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),cx=unary(cut,x),raw=cut_family(s),g=set_in(x,s);
  Symbol z=set_subset_witness(cx,raw),h=and(g,set_in(z,cx));
  Theorem member=family_introduce(z,s,x,logic_extract(h,g),logic_extract(h,set_in(z,cx)));
  return set_subset_intro(cx,raw,logic_curry(member));
}
static Theorem family_contains(Symbol s,Symbol x,Theorem member) {
  const ProofRecipe r={.library=true,.name="real cut family contains.v1",.arity=2,.derive=family_contains_schema};
  Theorem rule=proof_recipe_apply(&r,s,x,Y);
  return bool_implication_transitive(matched(member,get_thm(rule)->x),rule);
}
static Theorem family_bound_schema(Symbol s,Symbol y,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),upper=require_real_upper_bound(state),cy=unary(cut,y),raw=cut_family(s),g=term(upper,s,y);
  Symbol z=set_subset_witness(raw,cy),h=and(g,set_in(z,raw));
  Theorem bounds=logic_and_right(logic_rewrite(logic_extract(h,g),opened(upper,s,y)));
  FamilyWitness w=family_eliminate(z,s,logic_extract(h,set_in(z,raw)));
  Theorem at=fol_all_eliminate(bounds,w.value);ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem le=logic_apply(at,matched(w.index,implication.x));
  Theorem inclusion=logic_rewrite(le,comparison_cuts(require_real_le(state),w.value,y));
  Theorem member=logic_apply(bool_implication_transitive(inclusion,set_subset_eliminate(z,unary(cut,w.value),cy)),w.member);
  return set_subset_intro(raw,cy,logic_curry(member));
}
static Theorem family_bound(Symbol s,Symbol y,Theorem upper) {
  const ProofRecipe r={.library=true,.name="real cut family upper bound.v1",.arity=2,.derive=family_bound_schema};
  Theorem rule=proof_recipe_apply(&r,s,y,Y);
  return bool_implication_transitive(matched(upper,get_thm(rule)->x),rule);
}
static Theorem family_valid_schema(Symbol s,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol cut=require_real_cut(state),valid=require_dedekind_cut(state),defined=require_real_sup_defined(state),q=require_rational_set(state);
  Symbol raw=cut_family(s),g=unary(defined,s);Theorem facts[5];
  Theorem assumptions=logic_rewrite(logic_assume(g),opened(defined,s,s));
  Theorem nonempty=logic_and_left(assumptions),ex=logic_and_right(assumptions);
  Symbol bound=fol_witness(get_thm(ex)->y,true);Theorem upper=fol_exists_eliminate(ex);
  Symbol cb=unary(cut,bound);Theorem bounded=family_bound(s,bound,upper);
  Theorem bound_valid=logic_from_truth(g,real_fact("real-cut-valid",bound,bound));
  facts[0]=bool_implication_transitive(bool_implications_conjoin(bounded,cut_property(bound_valid,0)),set_subset_transitive(raw,cb,q));
  Symbol index=set_nonempty_witness(s),ci=unary(cut,index);
  Theorem indexed=bool_implication_transitive(nonempty,set_nonempty_member(s));
  Theorem typed=logic_from_truth(g,real_fact("real-cut-valid",index,index));
  Theorem inside=bool_implication_transitive(cut_property(typed,1),set_nonempty_member(ci));
  Symbol point=set_nonempty_witness(ci);
  inside=family_introduce(point,s,index,indexed,inside);facts[1]=set_member_nonempty(raw,point,inside);

  Symbol equal=eq_value(raw,q),h=and(g,equal);
  Theorem inclusion=logic_eq_rewrite(logic_weaken(h,bounded),fol_object_congruence(logic_extract(h,equal),term(sets.Subset,context.Bvar0,ctx_lift(cb))));
  Theorem same=logic_rewrite(bool_implications_conjoin(logic_weaken(h,cut_property(bound_valid,0)),inclusion),set_extensionality(cb,q));
  Theorem impossible=logic_contradiction(same,logic_weaken(h,cut_property(bound_valid,2)),boolean.False);
  Theorem negative=real_chain(proof_expand(boolean.Impl,equal,boolean.False),bool_or_false(unary(boolean.Not,equal)));
  facts[2]=logic_rewrite(logic_curry(impossible),negative);

  Theorem definition=opened(valid,raw,raw);Symbol parts[5],rest=get_thm(definition)->f;
  for(unsigned i=0;i<4;++i){ThmBody d=real_application(rest,boolean.And);parts[i]=d.x;rest=d.y;}parts[4]=rest;
  point=fol_witness(parts[3],false);Symbol large=unary(boolean.P0,point),small=unary(boolean.P1,point);
  Theorem evaluation=fol_evaluate(point,fol_body(parts[3],false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  h=and(g,body.x);Theorem premise=logic_extract(h,body.x),tail=logic_and_right(premise);
  FamilyWitness w=family_eliminate(large,s,logic_and_left(premise));
  typed=logic_from_truth(h,real_fact("real-cut-valid",w.value,w.value));
  Theorem carrier=proof_equation(proof_template_instantiate(number_set_rational_membership(state),small,small));
  Theorem rational=logic_rewrite(matched(logic_and_left(tail),get_thm(carrier)->out),carrier);
  inside=cut_lower(unary(cut,w.value),large,small,typed,w.member,rational,logic_and_right(tail));
  inside=family_introduce(small,s,w.value,w.index,inside);
  facts[3]=fol_all_intro(parts[3],logic_curry(matched(inside,body.y)));

  point=fol_witness(parts[4],false);evaluation=fol_evaluate(point,fol_body(parts[4],false));
  body=real_application(get_thm(evaluation)->f,boolean.Impl);h=and(g,body.x);
  w=family_eliminate(point,s,logic_extract(h,body.x));
  typed=logic_from_truth(h,real_fact("real-cut-valid",w.value,w.value));
  Theorem at=fol_all_eliminate(cut_property(typed,4),point);ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  ex=logic_apply(at,matched(w.member,implication.x));Symbol next=fol_witness(get_thm(ex)->y,true);
  Theorem witness=fol_exists_eliminate(ex);
  inside=family_introduce(next,s,w.value,w.index,logic_and_left(witness));
  ex=fol_exists_intro(body.y,next,bool_implications_conjoin(inside,logic_and_right(witness)));
  facts[4]=fol_all_intro(parts[4],logic_curry(ex));
  Theorem result=matched(facts[4],parts[4]);
  for(int i=3;i>=0;--i)result=bool_implications_conjoin(matched(facts[i],parts[i]),result);
  return logic_rewrite_reverse(result,definition);
}
static Theorem family_valid(Symbol s,Theorem defined) {
  const ProofRecipe r={.library=true,.name="real cut family validity.v1",.arity=3,.derive=family_valid_schema};
  Theorem rule=proof_recipe_apply(&r,s,Y,Y);
  return bool_implication_transitive(matched(defined,get_thm(rule)->x),rule);
}
static Theorem supremum_decoded_schema(Symbol s,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;Symbol defined=require_real_sup_defined(state),sup=require_real_sup(state),cut=require_real_cut(state);
  Symbol g=unary(defined,s),raw=cut_family(s);Theorem definition=opened(sup,s,s);
  Theorem decoded=unary_equality(cut,exact_under(g,definition));
  return equal_chain(decoded,real_use("real-cut-encode",raw,raw,family_valid(s,logic_assume(g))));
}
static Theorem supremum_decoded(Symbol s,Theorem defined) {
  const ProofRecipe r={.library=true,.name="real supremum decoded.v1",.arity=3,.derive=supremum_decoded_schema};
  Theorem rule=proof_recipe_apply(&r,s,Y,Y);
  return bool_implication_transitive(matched(defined,get_thm(rule)->x),rule);
}
typedef struct {FolFold folds[11];} SupremumScope;
static void supremum_begin(SupremumScope *scope) {
  const char *deps[]={"real-cut-valid","real-cut-encode"};
  for(unsigned i=0;i<2;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol defined=require_real_sup_defined(state),upper=require_real_upper_bound(state),sup=require_real_sup(state),cut=require_real_cut(state),le=require_real_le(state);
  Symbol ops[]={defined,upper,sup,cut,le,require_real_encode(state),require_dedekind_cut(state),require_rational_set(state),require_rational(state),require_rational_less(state),require_real_set(state)};
  fol_prove_constant(require_rational_set(state));fol_prove_constant(require_real_set(state));
  fol_prove_unary(defined);fol_prove_unary(sup);fol_prove_unary(cut);fol_prove_unary(ops[5]);fol_prove_unary(ops[6]);fol_prove_unary(ops[8]);
  for(unsigned i=0;i<11;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(scope->folds+i,ops[i]);}
}
static void supremum_end(SupremumScope *scope) {
  for(int i=10;i>=0;--i)fol_fold_end(scope->folds+i);
}
static Theorem supremum_upper(void) {
  SupremumScope scope;supremum_begin(&scope);
  Symbol defined=require_real_sup_defined(state),upper=require_real_upper_bound(state),sup=require_real_sup(state),cut=require_real_cut(state),le=require_real_le(state);
  Symbol g=unary(defined,X),value=unary(sup,X);
  Theorem assumption=logic_assume(g),decoded=supremum_decoded(X,assumption);
  Theorem ex=logic_and_right(logic_rewrite(assumption,opened(defined,X,X)));
  Symbol bound=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem carrier=logic_and_left(logic_rewrite(witness,opened(upper,X,bound)));
  Theorem definition=opened(upper,X,value);ThmBody parts=real_application(get_thm(definition)->f,boolean.And);
  Symbol x=fol_witness(parts.y,false);Theorem evaluation=fol_evaluate(x,fol_body(parts.y,false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  Symbol h=and(g,body.x);Theorem member=matched(logic_extract(h,body.x),set_in(x,X));
  Theorem inclusion=family_contains(X,x,member);
  Theorem change=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,decoded)),term(sets.Subset,ctx_lift(unary(cut,x)),context.Bvar0));
  inclusion=logic_eq_rewrite(inclusion,change);
  Theorem opening=comparison_cuts(le,x,value);
  inclusion=logic_rewrite_reverse(matched(inclusion,get_thm(opening)->f),opening);
  Theorem all=fol_all_intro(parts.y,logic_curry(matched(inclusion,body.y)));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(matched(carrier,parts.x),all),definition);
  supremum_end(&scope);
  return proof_equation(result);
}

static Theorem supremum_least(void) {
  SupremumScope scope;supremum_begin(&scope);
  Symbol defined=require_real_sup_defined(state),upper=require_real_upper_bound(state),sup=require_real_sup(state),cut=require_real_cut(state),le=require_real_le(state);
  Symbol g=and(unary(defined,X),term(upper,X,Y)),cy=unary(cut,Y),value=unary(sup,X);
  Theorem decoded=supremum_decoded(X,logic_extract(g,unary(defined,X)));
  Theorem bounded=family_bound(X,Y,logic_extract(g,term(upper,X,Y)));
  Theorem change=fol_object_congruence(logic_eq_symmetry(decoded),term(sets.Subset,context.Bvar0,ctx_lift(cy)));
  bounded=logic_eq_rewrite(bounded,change);
  Theorem opening=comparison_cuts(le,value,Y);
  Theorem result=logic_rewrite_reverse(matched(bounded,get_thm(opening)->f),opening);
  supremum_end(&scope);return proof_equation(result);
}

static Theorem singleton_upper_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol real=require_real(state),carrier=require_real_set(state),upper=require_real_upper_bound(state),le=require_real_le(state),cut=require_real_cut(state);
  Symbol s=set_singleton(x),g=unary(real,x),z=set_subset_witness(s,carrier),h=and(g,set_in(z,s));
  Theorem typed=logic_extract(h,g),membership=real_exact("real-set-membership",x,x);
  Theorem inside=logic_rewrite_reverse(matched(typed,get_thm(membership)->f),membership);
  Theorem equal=logic_rewrite(logic_extract(h,set_in(z,s)),set_singleton_membership(z,x));
  inside=logic_eq_rewrite(inside,logic_eq_argument(sets.In,logic_eq_symmetry(equal),carrier,false));
  Theorem subset=set_subset_intro(s,carrier,logic_curry(inside));
  Theorem definition=opened(upper,s,x);ThmBody parts=real_application(get_thm(definition)->f,boolean.And);
  z=fol_witness(parts.y,false);Theorem evaluation=fol_evaluate(z,fol_body(parts.y,false));ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  h=and(g,body.x);equal=logic_rewrite(matched(logic_extract(h,body.x),set_in(z,s)),set_singleton_membership(z,x));
  Theorem reflexive=real_chain(proof_equation(set_subset_reflexive(unary(cut,x))),proof_symm(comparison_cuts(le,x,x)));
  Theorem below=logic_from_truth(h,reflexive);
  Theorem transport=fol_object_congruence(logic_eq_symmetry(equal),term(le,context.Bvar0,ctx_lift(x)));
  below=logic_eq_rewrite(below,transport);
  Theorem all=fol_all_intro(parts.y,logic_curry(matched(below,body.y)));
  return logic_rewrite_reverse(bool_implications_conjoin(matched(subset,parts.x),all),definition);
}
static Theorem singleton_upper(Symbol x,Theorem typed) {
  const ProofRecipe r={.library=true,.name="real singleton upper bound.v1",.arity=3,.derive=singleton_upper_schema};
  Theorem rule=proof_recipe_apply(&r,x,Y,Y);
  return bool_implication_transitive(matched(typed,get_thm(rule)->x),rule);
}
/* This order-only interface is independent of the cut construction. */
static Theorem supremum_maximum(void) {
  const char *deps[]={"real-sup-upper","real-sup-least","real-le-antisymmetric","real-sup-valid","real-normalize"};
  for(unsigned i=0;i<5;++i)require_real_theorem(state,real_challenge(deps[i]));
  SupremumScope scope;supremum_begin(&scope);
  Symbol upper=require_real_upper_bound(state),sup=require_real_sup(state),defined=require_real_sup_defined(state);
  Symbol s=X,x=Y,g=and(term(upper,s,x),set_in(x,s)),value=unary(sup,s);
  Theorem bound=logic_and_left(logic_assume(g)),member=logic_and_right(logic_assume(g));
  Theorem nonempty=set_member_nonempty(s,x,member),definition=opened(defined,s,s);
  ThmBody parts=real_application(get_thm(definition)->f,boolean.And);
  Theorem ex=fol_exists_intro(parts.y,x,bound);
  Theorem exists=logic_rewrite_reverse(bool_implications_conjoin(matched(nonempty,parts.x),ex),definition);
  Theorem least=real_use("real-sup-least",s,x,bool_implications_conjoin(exists,bound));
  Theorem highest=real_use("real-sup-upper",s,s,exists);
  Theorem all=logic_and_right(logic_rewrite(highest,opened(upper,s,value)));
  Theorem at=fol_all_eliminate(all,x);ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem below=logic_apply(at,matched(member,implication.x));
  Theorem antisym=real_exact("real-le-antisymmetric",value,x);
  Theorem equality=logic_rewrite(matched(bool_implications_conjoin(least,below),get_thm(antisym)->out),antisym);
  Theorem normal=real_use("real-normalize",value,value,logic_from_truth(g,real_fact("real-sup-valid",s,s)));
  equality=equal_chain(logic_eq_symmetry(normal),equality);
  supremum_end(&scope);return proof_equation(equality);
}
static Theorem supremum_singleton(void) {
  const char *deps[]={"real-set-membership","real-normalize-valid","real-sup-maximum","real-normalize-idempotent"};
  for(unsigned i=0;i<4;++i)require_real_theorem(state,real_challenge(deps[i]));
  SupremumScope scope;supremum_begin(&scope);
  Symbol x=unary(require_to_real(state),X),s=set_singleton(x);
  Theorem typed=logic_from_truth(boolean.True,real_fact("real-normalize-valid",X,X));
  Theorem bound=singleton_upper(x,typed),member=logic_from_truth(boolean.True,proof_symm(set_singleton_contains(x)));
  Theorem result=real_use("real-sup-maximum",s,x,bool_implications_conjoin(bound,member));
  result=equal_chain(result,exact_under(boolean.True,real_exact("real-normalize-idempotent",X,X)));
  supremum_end(&scope);return logic_close(result);
}
static Theorem real_cut_normalized(Symbol a);
static Theorem real_compare_normalized(Symbol op,Symbol a,Symbol b);
static Theorem maximum_duality(void);
static Theorem supremum_pair(void) {
  return eq_introduce(proof_symm(opened(require_real_max(state),X,Y)));
}

/* Restriction of upper bounds is an order-level fact. Keep it reusable,
 * rather than expanding the cut family in each monotonicity application. */
static Theorem upper_restrict_schema(Symbol a,Symbol b,Symbol y) {
  Symbol upper=require_real_upper_bound(state),carrier=require_real_set(state);
  Symbol inclusion=term(sets.Subset,a,b),g=and(inclusion,term(upper,b,y));
  Theorem bound=logic_rewrite(logic_and_right(logic_assume(g)),opened(upper,b,y));
  Theorem subset=bool_implication_transitive(
      bool_implications_conjoin(logic_and_left(logic_assume(g)),logic_and_left(bound)),
      set_subset_transitive(a,b,carrier));
  Theorem definition=opened(upper,a,y);ThmBody parts=real_application(get_thm(definition)->f,boolean.And);
  Symbol x=fol_witness(parts.y,false);
  Theorem evaluation=fol_evaluate(x,fol_body(parts.y,false));
  ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);
  Symbol h=and(g,body.x);
  Theorem member=matched(logic_extract(h,body.x),set_in(x,a));
  Theorem inside=logic_apply(bool_implication_transitive(logic_extract(h,inclusion),set_subset_eliminate(x,a,b)),member);
  Theorem at=fol_all_eliminate(logic_weaken(h,logic_and_right(bound)),x);
  ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem below=logic_apply(at,matched(inside,implication.x));
  Theorem all=fol_all_intro(parts.y,logic_curry(matched(below,body.y)));
  return logic_rewrite_reverse(bool_implications_conjoin(matched(subset,parts.x),all),definition);
}
static Theorem upper_restrict(Symbol a,Symbol b,Symbol y,Theorem assumptions) {
  const ProofRecipe r={.library=true,.name="real upper bound restriction.v1",.arity=3,.derive=upper_restrict_schema};
  Theorem rule=proof_recipe_apply(&r,a,b,y);
  return bool_implication_transitive(matched(assumptions,get_thm(rule)->x),rule);
}
static Theorem supremum_monotone(void) {
  require_real_theorem(state,real_challenge("real-sup-upper"));
  require_real_theorem(state,real_challenge("real-sup-least"));
  SupremumScope scope;supremum_begin(&scope);
  Symbol defined=require_real_sup_defined(state),sup=require_real_sup(state);
  Symbol dx=unary(defined,X),dy=unary(defined,Y),inclusion=term(sets.Subset,X,Y);
  Symbol g=and(and(dx,dy),inclusion),sy=unary(sup,Y);
  Theorem bound=real_use("real-sup-upper",Y,Y,logic_extract(g,dy));
  bound=upper_restrict(X,Y,sy,bool_implications_conjoin(logic_extract(g,inclusion),bound));
  Theorem result=real_use("real-sup-least",X,sy,bool_implications_conjoin(logic_extract(g,dx),bound));
  supremum_end(&scope);return proof_equation(result);
}
static Theorem supremum_over_image(void) {
  return eq_introduce(opened(require_real_sup_over(state),X,Y));
}

/* The lower rational approximations recover their cut by union. This is
 * the one representation bridge needed by the supremum-based interface. */
static Theorem rational_family_schema(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol cut=require_real_cut(state),c=unary(cut,x),family=cut_family(c);
  Theorem subsets[2];
  Symbol z=set_subset_witness(family,c),g=set_in(z,family);
  FamilyWitness w=family_eliminate(z,c,logic_assume(g));
  Theorem valid=logic_from_truth(g,real_fact("real-cut-valid",x,x)),rw=cut_member_rational(c,w.value,valid,w.index);
  Theorem decoded=decode_rational_under(w.value,rw);
  Theorem member=logic_eq_rewrite(w.member,logic_eq_argument(sets.In,decoded,z,true));
  Theorem parts=logic_rewrite(member,cut_member(z,w.value));
  member=cut_lower(c,w.value,z,valid,w.index,logic_and_left(parts),logic_and_right(parts));
  subsets[0]=set_subset_intro(family,c,logic_from_truth(boolean.True,proof_equation(member)));

  z=set_subset_witness(c,family);g=set_in(z,c);valid=logic_from_truth(g,real_fact("real-cut-valid",x,x));
  Theorem at=fol_all_eliminate(cut_property(valid,4),z);
  ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem ex=logic_apply(at,matched(logic_assume(g),implication.x));
  Symbol next=fol_witness(get_thm(ex)->y,true);Theorem witness=fol_exists_eliminate(ex);
  Theorem index=logic_and_left(witness),rz=cut_member_rational(c,z,valid,logic_assume(g));
  rw=cut_member_rational(c,next,valid,index);
  member=logic_rewrite_reverse(bool_implications_conjoin(rz,logic_and_right(witness)),cut_member(z,next));
  decoded=decode_rational_under(next,rw);
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(decoded),z,true));
  member=family_introduce(z,c,next,index,member);
  subsets[1]=set_subset_intro(c,family,logic_from_truth(boolean.True,proof_equation(member)));
  return exact_truth(logic_close(logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(family,c))));
}
static Theorem rational_family(Symbol x) {
  const ProofRecipe r={.library=true,.name="real rational approximation cut family.v1",.arity=3,.equation=true,.derive=rational_family_schema};
  return proof_recipe_apply(&r,x,Y,Y);
}
static Theorem rational_approximation(void) {
  const char *deps[]={"real-cut-valid","real-encode-cut","real-encode-rational"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("to-rat-identity"));
  SupremumScope scope;supremum_begin(&scope);
  Symbol c=unary(require_real_cut(state),X);
  Theorem result=opened(require_real_sup(state),c,c);
  result=real_chain(result,proof_diagonal_congruence(require_real_encode(state),rational_family(X)));
  result=real_chain(result,real_exact("real-encode-cut",X,X));
  supremum_end(&scope);return eq_introduce(result);
}

static Theorem upper_transitive_schema(Symbol s,Symbol x,Symbol y) {
  Symbol upper=require_real_upper_bound(state),le=require_real_le(state);
  Symbol order=term(le,x,y),g=and(term(upper,s,x),order);
  Theorem bound=logic_rewrite(logic_and_left(logic_assume(g)),opened(upper,s,x));
  Theorem opening=opened(upper,s,y);ThmBody parts=real_application(get_thm(opening)->f,boolean.And);
  Symbol z=fol_witness(parts.y,false);Theorem evaluation=fol_evaluate(z,fol_body(parts.y,false));
  ThmBody body=real_application(get_thm(evaluation)->f,boolean.Impl);Symbol h=and(g,body.x);
  Theorem at=fol_all_eliminate(logic_weaken(h,logic_and_right(bound)),z);
  ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem below=logic_apply(at,matched(logic_extract(h,body.x),implication.x));
  below=real_use("real-le-transitive",term(boolean.Pair,z,x),y,
      bool_implications_conjoin(below,logic_extract(h,order)));
  Theorem all=fol_all_intro(parts.y,logic_curry(matched(below,body.y)));
  return logic_rewrite_reverse(bool_implications_conjoin(matched(logic_and_left(bound),parts.x),all),opening);
}
static Theorem upper_transitive(Symbol s,Symbol x,Symbol y,Theorem assumptions) {
  const ProofRecipe r={.library=true,.name="real upper bound transitivity.v1",.arity=3,.derive=upper_transitive_schema};
  Theorem rule=proof_recipe_apply(&r,s,x,y);
  return bool_implication_transitive(matched(assumptions,get_thm(rule)->x),rule);
}
static Theorem supremum_upper_characterization(void) {
  const char *deps[]={"real-sup-upper","real-sup-least","real-le-transitive"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  SupremumScope scope;supremum_begin(&scope);
  Symbol g=unary(require_real_sup_defined(state),X),sup=unary(require_real_sup(state),X);
  Symbol bound=term(require_real_upper_bound(state),X,Y),order=term(require_real_le(state),sup,Y);
  Symbol h=and(g,bound);
  Theorem forward=real_use("real-sup-least",X,Y,logic_assume(h));
  h=and(g,order);
  Theorem upper=real_use("real-sup-upper",X,X,logic_extract(h,g));
  Theorem backward=upper_transitive(X,sup,Y,bool_implications_conjoin(upper,logic_extract(h,order)));
  Theorem result=logic_equivalence(logic_curry(matched(forward,order)),logic_curry(matched(backward,bound)));
  supremum_end(&scope);return proof_equation(result);
}

/* The finite supremum and cut-order bridge are foundational: they must not
 * depend on public real order or maximum laws. */
static Theorem pair_family_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol cut=require_real_cut(state),s=set_upair(a,b),ca=unary(cut,a),cb=unary(cut,b);
  fol_prove_constant(require_rational_set(state));
  fol_prove_unary(cut);FolFold fold;fol_fold_begin(&fold,cut);
  Symbol family=cut_family(s),both=set_union2(ca,cb);Theorem subsets[2];
  Symbol z=set_subset_witness(family,both),g=set_in(z,family);
  FamilyWitness w=family_eliminate(z,s,logic_assume(g));
  Theorem cases=logic_rewrite(w.index,set_upair_membership(w.value,a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol value=i?b:a,equal=eq_value(w.value,value),h=and(g,equal);
    Theorem decoded=unary_equality(cut,logic_extract(h,equal));
    Theorem member=logic_eq_rewrite(logic_weaken(h,w.member),logic_eq_argument(sets.In,decoded,z,true));
    member=logic_or_intro(member,set_in(z,i?ca:cb),i);
    branches[i]=logic_rewrite_reverse(member,set_union2_membership(z,ca,cb));
  }
  Theorem member=logic_or_cases(cases,branches[0],branches[1]);
  subsets[0]=set_subset_intro(family,both,logic_from_truth(boolean.True,proof_equation(member)));
  z=set_subset_witness(both,family);g=set_in(z,both);
  cases=logic_rewrite(logic_assume(g),set_union2_membership(z,ca,cb));
  for(unsigned i=0;i<2;++i) {
    Symbol value=i?b:a,h=and(g,set_in(z,i?cb:ca));
    Theorem index=logic_or_intro(logic_from_truth(h,proof_equation(eq_reflexive(value))),eq_value(value,i?a:b),i);
    index=logic_rewrite_reverse(index,set_upair_membership(value,a,b));
    branches[i]=family_introduce(z,s,value,index,logic_extract(h,set_in(z,i?cb:ca)));
  }
  member=logic_or_cases(cases,branches[0],branches[1]);
  subsets[1]=set_subset_intro(both,family,logic_from_truth(boolean.True,proof_equation(member)));
  Theorem result=exact_truth(logic_close(logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(family,both))));
  fol_fold_end(&fold);return result;
}
static Theorem maximum_cut_encoding_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol to=require_to_real(state),cut=require_real_cut(state),enc=require_real_encode(state);
  Symbol na=unary(to,a),nb=unary(to,b),s=set_upair(na,nb);
  const ProofRecipe family={.library=true,.name="real pair cut family.v1",.arity=3,.equation=true,.derive=pair_family_schema};
  Theorem t=real_chain(opened(require_real_max(state),a,b),opened(require_real_sup(state),s,s));
  t=real_chain(t,proof_diagonal_congruence(enc,proof_recipe_apply(&family,na,nb,Y)));
  Theorem normalize=proof_congruence(sets.Union2,real_cut_normalized(a),real_cut_normalized(b));
  (void)cut;
  return real_chain(t,proof_diagonal_congruence(enc,normalize));
}
static Theorem maximum_cut_encoding(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real maximum cut encoding.v1",.arity=3,.equation=true,.derive=maximum_cut_encoding_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem real_order_cuts_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  const char *deps[]={"cut-union-valid","real-cut-injective","real-max-valid","real-normalize","real-cut-encode","real-cut-valid"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol cut=require_real_cut(state),max=require_real_max(state),enc=require_real_encode(state),to=require_to_real(state);
  Symbol ca=unary(cut,a),cb=unary(cut,b),both=set_union2(ca,cb),value=term(max,a,b);
  Symbol ops[]={cut,max,enc,to,require_dedekind_cut(state),require_real(state)};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem typed=bool_implications_conjoin(logic_from_truth(boolean.True,real_fact("real-cut-valid",a,a)),logic_from_truth(boolean.True,real_fact("real-cut-valid",b,b)));
  Theorem valid=real_use("cut-union-valid",ca,cb,typed);
  Theorem decoded=proof_diagonal_congruence(cut,maximum_cut_encoding(a,b));
  decoded=real_chain(decoded,exact_truth(logic_close(real_use("real-cut-encode",both,both,valid))));
  Theorem normal=exact_truth(logic_close(real_use("real-normalize",value,value,logic_from_truth(boolean.True,real_fact("real-max-valid",a,b)))));
  Theorem injective=real_exact("real-cut-injective",value,b);
  injective=real_chain(injective,proof_congruence(equality_axioms.Eq,normal,proof_refl(unary(to,b))));
  Theorem t=real_chain(opened(require_real_le(state),a,b),proof_symm(injective));
  t=real_chain(t,proof_congruence(equality_axioms.Eq,decoded,proof_refl(cb)));
  t=real_chain(t,proof_symm(set_subset_union(ca,cb)));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
static Theorem real_order_cuts(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="real order cut inclusion.v1",.arity=3,.equation=true,.derive=real_order_cuts_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
/* Approximation follows solely from the least-upper-bound interface. Keep
 * the supremum and order boundaries opaque; no cut representation is used. */
static Theorem supremum_approximation(void) {
  require_real_theorem(state,real_challenge("real-sup-upper"));
  require_real_theorem(state,real_challenge("real-sup-least"));
  Symbol defined=require_real_sup_defined(state),upper=require_real_upper_bound(state),sup=require_real_sup(state),lt=require_real_less(state),le=require_real_le(state);
  Symbol ops[]={defined,upper,sup,lt,le};FolFold folds[5];fol_prove_constant(require_real_set(state));
  fol_prove_unary(defined);fol_prove_unary(sup);
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol challenge=definition_require(state,&real_challenge("real-sup-approximation")->recipe);
  ThmBody statement=real_application(get_thm(opened(challenge,X,Y))->f,boolean.Impl);
  Symbol value=unary(sup,X),g=and(unary(defined,X),term(lt,Y,value)),exists=statement.y,neg=unary(boolean.Not,exists),h=and(g,neg);
  Theorem bound=real_use("real-sup-upper",X,X,logic_extract(h,unary(defined,X)));
  Theorem typed=logic_and_left(logic_rewrite(bound,opened(upper,X,value)));
  Theorem def=opened(upper,X,Y);Symbol all=real_application(get_thm(def)->f,boolean.And).y,w=fol_witness(all,false);
  Symbol k=and(h,set_in(w,X)),bad=term(lt,Y,w),j=and(k,bad);
  Theorem candidate=fol_exists_intro(exists,w,bool_implications_conjoin(logic_extract(j,set_in(w,X)),logic_extract(j,bad)));
  Theorem contradiction=logic_contradiction(candidate,logic_extract(j,neg),boolean.False);
  Theorem reduction=real_chain(proof_expand(boolean.Impl,bad,boolean.False),bool_or_false(unary(boolean.Not,bad)));
  Theorem no_greater=logic_rewrite(logic_curry(contradiction),reduction);
  Theorem not_less=real_chain(proof_diagonal_congruence(boolean.Not,opened(lt,Y,w)),proof_equation_symm(proof_instantiate(boolean.involution,term(le,w,Y),Y)));
  Theorem order=logic_rewrite(no_greater,not_less);
  Theorem every=fol_all_intro(all,logic_curry(order));
  Theorem upper_bound=logic_rewrite_reverse(matched(bool_implications_conjoin(typed,every),get_thm(def)->f),def);
  Theorem least=real_use("real-sup-least",X,Y,bool_implications_conjoin(logic_extract(h,unary(defined,X)),upper_bound));
  Theorem contrary=logic_rewrite(logic_extract(h,term(lt,Y,value)),opened(lt,Y,value));
  least=matched(least,term(le,value,Y));
  contrary=matched(contrary,unary(boolean.Not,term(le,value,Y)));
  contradiction=logic_contradiction(least,contrary,boolean.False);
  reduction=real_chain(proof_expand(boolean.Impl,neg,boolean.False),bool_or_false(unary(boolean.Not,neg)));
  Theorem result=logic_rewrite(logic_curry(contradiction),reduction);
  result=logic_rewrite(result,proof_equation_symm(proof_instantiate(boolean.involution,exists,Y)));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
