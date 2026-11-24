/* Radius estimates are separate from the finite-cover argument. Their
 * existential witnesses stay abstract; no numeral arithmetic is needed. */
static Theorem positive_radius_split(void) {
  const char *deps[]={"real-rational-density","real-min-valid","real-le-linear","real-le-min","real-min-comm",
    "real-add-assoc","real-add-comm","real-add-inverse","real-add-zero","real-le-transitive"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[6],minfold,realfold,ratfold;proximity_scopes(folds);
  Symbol min=require_real_min(topology_state),real=require_real(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state);
  Symbol add=require_real_add(topology_state),sub=require_real_sub(topology_state),to=require_to_real(topology_state),z=boolean.False;
  Symbol rational=require_rational(topology_state);
  proof_recipes_add_constructor(min);proof_recipes_add_constructor(real);proof_recipes_add_constructor(rational);
  fol_fold_begin(&minfold,min);fol_fold_begin(&realfold,real);fol_fold_begin(&ratfold,rational);
  Symbol g=term(lt,z,X);
  Theorem ex=real_use("real-rational-density",z,X,logic_assume(g));
  Symbol w=fol_witness(get_thm(ex)->y,true),t=unary(to,w),rest=term(sub,X,t),radius=term(min,t,rest);
  Theorem between=logic_and_right(fol_exists_eliminate(ex));
  Theorem positive=logic_rewrite_reverse(logic_and_left(between),comparison_second_normalized(lt,z,w));
  Theorem before=logic_rewrite_reverse(logic_and_right(between),lt_first_normalized(w,X));
  Theorem gap=strict_add(t,X,unary(require_real_neg(topology_state),t),before);
  gap=logic_rewrite(gap,proof_congruence(lt,real_eq("real-add-inverse",t,t),proof_symm(topology_opened(sub,X,t))));
  Theorem small=min_positive(t,rest,positive,gap);
  Theorem bound=sum_order(radius,t,radius,rest,logic_from_truth(g,min_bound(t,rest,false)),logic_from_truth(g,min_bound(t,rest,true)));
  Theorem sum=topology_chain(real_eq("real-add-comm",t,rest),subtract_add_cancel(X,t));
  bound=logic_rewrite(bound,proof_congruence(le,proof_refl(term(add,radius,radius)),sum));
  bound=logic_rewrite(bound,comparison_second_normalized(le,term(add,radius,radius),X));
  Theorem typed=logic_from_truth(g,real_truth(topology_state,"real-min-valid",t,rest));
  Symbol challenge=definition_require(topology_state,&jordan_challenge("positive-radius-split")->recipe);
  Symbol exists=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(exists,radius,bool_implications_conjoin(bool_implications_conjoin(typed,small),bound));
  fol_fold_end(&ratfold);fol_fold_end(&realfold);fol_fold_end(&minfold);proximity_end(folds);return result;
}

/* A single global Lipschitz bound supplies delta=epsilon, independently of
 * the chosen domain. No compactness or choice of local radii is involved. */
static Theorem uniform_nonexpansive(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  Symbol nonexp=require_real_complex_nonexpansive(topology_state),uniform=require_real_complex_uniform(topology_state),real=require_real(topology_state);
  Symbol lt=require_real_less(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Symbol ops[]={real,lt,d,apply,abs,sub,require_real_le(topology_state)};FolFold folds[7];
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol reals=require_real_set(topology_state),subset=set_subset(Y,reals),g=term(boolean.And,unary(nonexp,X),subset);
  Theorem given=logic_rewrite(logic_extract(g,unary(nonexp,X)),topology_opened(nonexp,X,X));
  Theorem typed=logic_and_left(given),bound=logic_and_right(given),outer=topology_opened(uniform,X,Y);
  Symbol all=topology_application(topology_application(get_thm(outer)->f,boolean.And).y,boolean.And).y;
  Symbol e=fol_witness(all,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,eps.x),exists=eps.y;
  ThmBody delta=topology_application(get_thm(fol_evaluate(e,fol_body(exists,true)))->f,boolean.And);
  Symbol pairs=delta.y,p=fol_witness(pairs,false),a=unary(boolean.P0,p),b=unary(boolean.P1,p);
  ThmBody inst=topology_application(get_thm(fol_evaluate(p,fol_body(pairs,false)))->f,boolean.Impl);
  Symbol k=term(boolean.And,h,inst.x),input=unary(abs,term(sub,a,b)),output=term(d,term(apply,X,a),term(apply,X,b));
  Theorem types[2];Symbol points[]={a,b};
  for(unsigned i=0;i<2;++i) {
    types[i]=topology_subset_member(points[i],Y,reals,logic_extract(k,subset),logic_extract(k,set_in(points[i],Y)));
    types[i]=logic_rewrite(types[i],real_eq("real-set-membership",points[i],points[i]));
  }
  Theorem law=fol_all_eliminate(logic_weaken(k,bound),term(boolean.Pair,a,b));
  Theorem estimate=logic_apply(law,topology_matched(bool_implications_conjoin(types[0],types[1]),topology_application(get_thm(law)->y,boolean.Impl).x));
  Theorem close=topology_weak_strict(output,input,e,estimate,logic_extract(k,term(lt,input,e)));
  Theorem every=fol_all_intro(pairs,logic_curry(close));
  Theorem witness=fol_exists_intro(exists,e,bool_implications_conjoin(logic_extract(h,eps.x),every));
  Theorem result=bool_implications_conjoin(typed,bool_implications_conjoin(logic_extract(g,subset),fol_all_intro(all,logic_curry(witness))));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(outer)->f),outer);
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Symbol radius_positive(Symbol x) {
  return term(boolean.And,unary(require_real(topology_state),x),term(require_real_less(topology_state),boolean.False,x));
}
static Symbol radius_all_positive(Symbol a) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),radius_positive(context.Bvar0));
}
static Symbol radius_lower(Symbol a,Symbol r) {
  return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),term(require_real_le(topology_state),ctx_lift(r),context.Bvar0));
}
static Symbol radius_bound(Symbol a) {
  return quant_exists_and(radius_positive(context.Bvar0),radius_lower(ctx_lift(a),context.Bvar0));
}
/* Specialize finite-set induction once. Empty sets use 1; adjoining x replaces
 * the old positive bound r by min(r,x). No enumeration of the set is built. */
static Theorem finite_positive_lower_bound(void) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-induction"));
  const char *deps[]={"real-min-valid","real-le-linear","real-le-min","real-min-comm","real-le-transitive"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  bounded_order_prepare();real_one_positive(topology_state);real_one_valid();
  Symbol ops[]={require_real(topology_state),require_real_less(topology_state),require_real_le(topology_state),require_real_min(topology_state),require_to_real(topology_state),require_finite(topology_state)};
  FolFold folds[6];for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol z=boolean.False,one=boolean.True,min=require_real_min(topology_state),le=require_real_le(topology_state);
  Symbol predicate=term(boolean.Impl,radius_all_positive(context.Bvar0),radius_bound(context.Bvar0));
  Theorem law=topology_cardinal_truth("finite-induction",predicate,predicate);
  ThmBody statement=topology_application(get_thm(law)->f,boolean.Impl),premise=topology_application(statement.x,boolean.And);
  Symbol baseguard=term(boolean.And,boolean.True,radius_all_positive(z)),emptyall=radius_lower(z,one),w=fol_witness(emptyall,false);
  Symbol h=term(boolean.And,baseguard,set_in(w,z));
  Theorem impossible=logic_rewrite(logic_extract(h,set_in(w,z)),set_empty(w));
  Theorem empty=fol_all_intro(emptyall,logic_curry(logic_contradiction(impossible,logic_from_truth(h,proof_symm(bool_evaluate(unary(boolean.Not,z)))),term(le,one,w))));
  Theorem positive=bool_implications_conjoin(logic_from_truth(baseguard,real_one_valid()),logic_from_truth(baseguard,real_one_positive(topology_state)));
  Theorem base=logic_curry(fol_exists_intro(radius_bound(z),one,bool_implications_conjoin(positive,empty)));
  Theorem evaluation=topology_chain(ite_round_definition(ctx_let(z,predicate)),fol_evaluate(z,predicate));
  base=logic_rewrite_reverse(topology_matched(base,get_thm(evaluation)->f),evaluation);
  Symbol pair=fol_witness(premise.y,false),a=unary(boolean.P0,pair),x=unary(boolean.P1,pair),joined=set_union2(a,set_singleton(x));
  Symbol fresh=unary(boolean.Not,set_in(x,a)),ih=term(boolean.Impl,radius_all_positive(a),radius_bound(a));
  Symbol g=term(boolean.And,term(boolean.And,term(boolean.And,boolean.True,fresh),ih),radius_all_positive(joined));
  Symbol all=radius_all_positive(a),v=fol_witness(all,false),k=term(boolean.And,g,set_in(v,a));
  Theorem member=logic_rewrite_reverse(logic_or_intro(logic_extract(k,set_in(v,a)),term(equality_axioms.Eq,v,x),false),set_insert_membership(v,a,x));
  Theorem values=fol_all_eliminate(logic_extract(k,radius_all_positive(joined)),v);
  Theorem inherited=fol_all_intro(all,logic_curry(logic_apply(values,member)));
  Theorem old=logic_apply(logic_extract(g,ih),inherited);Symbol r=fol_witness(get_thm(old)->y,true);Theorem oldparts=fol_exists_eliminate(old);
  Theorem self=logic_from_truth(g,proof_equation(eq_introduce(proof_refl(x))));
  member=logic_rewrite_reverse(logic_or_intro(self,set_in(x,a),true),set_insert_membership(x,a,x));
  Theorem xpos=logic_apply(fol_all_eliminate(logic_extract(g,radius_all_positive(joined)),x),member);
  Symbol m=term(min,r,x);Theorem small=min_positive(r,x,logic_and_right(logic_and_left(oldparts)),logic_and_right(xpos));
  Symbol lower=radius_lower(joined,m),y=fol_witness(lower,false),j=term(boolean.And,g,set_in(y,joined));
  Theorem cases=logic_rewrite(logic_extract(j,set_in(y,joined)),set_insert_membership(y,a,x));
  Symbol left=term(boolean.And,j,set_in(y,a)),right=term(boolean.And,j,term(equality_axioms.Eq,y,x));
  Theorem rb=logic_apply(fol_all_eliminate(logic_weaken(left,logic_and_right(oldparts)),y),logic_extract(left,set_in(y,a)));
  Theorem first=topology_transitive(m,r,y,logic_from_truth(left,min_bound(r,x,false)),rb);
  Theorem second=logic_eq_rewrite(logic_from_truth(right,min_bound(r,x,true)),topology_guarded_argument(le,logic_eq_symmetry(logic_extract(right,term(equality_axioms.Eq,y,x))),m,true));
  Theorem lowerall=fol_all_intro(lower,logic_curry(logic_or_cases(cases,first,second)));
  positive=bool_implications_conjoin(logic_from_truth(g,real_truth(topology_state,"real-min-valid",r,x)),small);
  Theorem next=fol_exists_intro(radius_bound(joined),m,bool_implications_conjoin(positive,lowerall));
  next=logic_curry(logic_curry(logic_curry(next)));
  next=topology_matched(next,get_thm(fol_evaluate(pair,fol_body(premise.y,false)))->f);
  Theorem steps=fol_all_intro(premise.y,next);
  Theorem induction=logic_apply(logic_from_truth(boolean.True,law),topology_matched(bool_implications_conjoin(base,steps),statement.x));
  Symbol finalguard=term(boolean.And,unary(require_finite(topology_state),X),radius_all_positive(X));
  Theorem at=fol_all_eliminate(logic_from_truth(finalguard,logic_close(induction)),X);
  at=logic_apply(at,topology_matched(logic_extract(finalguard,unary(require_finite(topology_state),X)),topology_application(get_thm(at)->y,boolean.Impl).x));
  at=topology_matched(at,term(boolean.Impl,radius_all_positive(X),radius_bound(X)));
  Theorem result=logic_apply(at,logic_extract(finalguard,radius_all_positive(X)));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
