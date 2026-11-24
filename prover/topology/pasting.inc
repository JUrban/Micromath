/* Pasting interfaces: evaluate and type the graph once, without exposing its
 * construction again in metric proofs. X packs the two original graphs. */
static Symbol glue_body(Symbol f,Symbol g,Symbol cut) {
  Symbol apply=require_graph_apply(topology_state),le=require_real_le(topology_state),to=require_to_real(topology_state);
  return ite(term(le,context.Bvar0,unary(to,ctx_lift(cut))),term(apply,ctx_lift(f),context.Bvar0),term(apply,ctx_lift(g),context.Bvar0));
}
static Theorem glue_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-graph-value"));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol f=unary(boolean.P0,X),g=unary(boolean.P1,X),c=unary(boolean.P0,Y),t=unary(boolean.P1,Y),op=require_glue_curve(topology_state),apply=require_graph_apply(topology_state);
  Symbol body=glue_body(f,g,c),graph=fun_graph(topology_state,require_real_set(topology_state),body),guard=unary(require_real(topology_state),t);
  Theorem value=real_graph_value_stored(body,t,logic_assume(guard));
  Theorem def=topology_opened(op,X,c);def=topology_chain(def,fol_equal(get_thm(def)->f,graph));
  value=topology_equal_chain(topology_exact_under(guard,proof_congruence(apply,def,proof_refl(t))),value);
  Symbol rhs=ite(term(require_real_le(topology_state),t,unary(require_to_real(topology_state),c)),term(apply,f,t),term(apply,g,t));
  value=topology_matched(value,eq_value(term(apply,term(op,X,c),t),rhs));
  topology_uniform_end(folds);return value;
}
static Theorem glue_map(void) {
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  FolFold folds[12],imagefold;topology_uniform_scopes(folds);fol_fold_binder_begin(&imagefold,sets.Image,2);
  Symbol map=require_real_complex_map(topology_state),f=unary(boolean.P0,X),g=unary(boolean.P1,X),guard=term(boolean.And,unary(map,f),unary(map,g));
  Symbol reals=require_real_set(topology_state),c=require_complex_set(topology_state),body=glue_body(f,g,Y),graph=fun_graph(topology_state,reals,body),range=set_image(reals,body);
  Symbol w=set_subset_witness(range,c),h=term(boolean.And,guard,set_in(w,range));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,range)),set_image_membership(w,reals,body));
  Symbol q=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Symbol apply=require_graph_apply(topology_state),a=term(apply,f,q),b=term(apply,g,q),test=term(require_real_le(topology_state),q,unary(require_to_real(topology_state),Y)),v=ite(test,a,b);
  Theorem cases=logic_from_truth(h,proof_equation(eq_ite_branches(test,a,b))),branches[2];
  Symbol fs[]={f,g},vs[]={a,b};
  for(unsigned i=0;i<2;++i) {
    Symbol equality=eq_value(v,vs[i]),k=term(boolean.And,h,equality);
    Theorem valid=map_curve_output(fs[i],q,logic_extract(k,unary(map,fs[i])),logic_weaken(k,logic_and_left(parts)));
    branches[i]=logic_eq_rewrite(valid,topology_guarded_argument(sets.In,logic_eq_symmetry(logic_extract(k,equality)),c,false));
  }
  Theorem valid=logic_or_cases(cases,branches[0],branches[1]);
  Theorem equality=topology_matched(logic_and_right(parts),eq_value(w,v));
  valid=logic_eq_rewrite(valid,topology_guarded_argument(sets.In,logic_eq_symmetry(equality),c,false));
  Theorem subset=set_subset_intro(range,c,logic_curry(valid));
  subset=logic_rewrite(subset,proof_congruence(sets.Subset,proof_symm(topology_exact_truth(fun_graph_range(topology_state,reals,body))),proof_refl(c)));
  Theorem properties=bool_implications_conjoin(logic_from_truth(guard,fun_graph_function(topology_state,reals,body)),bool_implications_conjoin(logic_from_truth(guard,fun_graph_domain(topology_state,reals,body)),subset));
  Theorem mapdef=topology_opened(map,graph,graph),typed=logic_rewrite_reverse(topology_matched(properties,get_thm(mapdef)->f),mapdef);
  Theorem def=topology_opened(require_glue_curve(topology_state),X,Y);def=topology_chain(def,fol_equal(get_thm(def)->f,graph));
  typed=logic_rewrite(typed,proof_diagonal_congruence(map,proof_symm(def)));
  fol_fold_end(&imagefold);topology_uniform_end(folds);return typed;
}
/* No restriction on how the nearby branch is selected is needed at a point
 * where the two continuous functions agree. */
static Theorem continuous_glue_cut(void) {
  require_topology_theorem(topology_state,jordan_challenge("glue-value"));
  const char *deps[]={"real-normalize-valid","real-min-valid","real-le-linear","real-le-min","real-min-comm"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12];topology_uniform_scopes(folds);
  Symbol f=unary(boolean.P0,X),g=unary(boolean.P1,X),c=unary(require_to_real(topology_state),Y),curve=term(require_glue_curve(topology_state),X,Y);
  Symbol at=require_real_complex_continuous_at(topology_state),apply=require_graph_apply(topology_state),lt=require_real_less(topology_state),d=require_plane_distance(topology_state),real=require_real(topology_state),min=require_real_min(topology_state);
  Symbol fc=term(apply,f,c),gc=term(apply,g,c),guard=term(boolean.And,term(boolean.And,term(at,f,c),term(at,g,c)),eq_value(fc,gc));
  Theorem def=topology_opened(at,curve,c);Symbol every=get_thm(def)->f,e=fol_witness(every,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,guard,eps.x);
  Theorem chosen[2];Symbol fs[]={f,g},r[2];
  for(unsigned i=0;i<2;++i) {
    Theorem cont=logic_rewrite(logic_extract(h,term(at,fs[i],c)),topology_opened(at,fs[i],c));
    Theorem ex=logic_apply(fol_all_eliminate(cont,e),logic_extract(h,eps.x));r[i]=fol_witness(get_thm(ex)->y,true);chosen[i]=fol_exists_eliminate(ex);
  }
  Symbol delta=term(min,r[0],r[1]);
  Theorem positive=min_positive(r[0],r[1],logic_and_right(logic_and_left(chosen[0])),logic_and_right(logic_and_left(chosen[1])));
  Theorem typed=logic_from_truth(h,real_truth(topology_state,"real-min-valid",r[0],r[1]));
  ThmBody target=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);Symbol allu=target.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,ua.x);
  Symbol a=term(apply,f,u),b=term(apply,g,u),test=term(require_real_le(topology_state),u,c),v=ite(test,a,b),input=unary(require_real_abs(topology_state),term(require_real_sub(topology_state),u,c));
  Theorem values=topology_implication("glue-value",X,term(boolean.Pair,Y,u),logic_extract(k,unary(real,u)));
  values=topology_matched(values,eq_value(term(apply,curve,u),v));
  Theorem cr=logic_from_truth(k,real_truth(topology_state,"real-normalize-valid",Y,Y));
  Theorem center=topology_implication("glue-value",X,term(boolean.Pair,Y,c),cr);
  center=topology_matched(center,eq_value(term(apply,curve,c),ite(term(require_real_le(topology_state),c,c),fc,gc)));
  Theorem same=fol_object_congruence(logic_eq_symmetry(logic_extract(k,eq_value(fc,gc))),ite(ctx_lift(term(require_real_le(topology_state),c,c)),ctx_lift(fc),context.Bvar0));
  same=topology_matched(same,eq_value(ite(term(require_real_le(topology_state),c,c),fc,gc),ite(term(require_real_le(topology_state),c,c),fc,fc)));
  center=topology_equal_chain(center,topology_equal_chain(same,topology_exact_under(k,ite_diagonal(term(require_real_le(topology_state),c,c),fc))));
  Theorem cases=logic_from_truth(k,proof_equation(eq_ite_branches(test,a,b))),branches[2];Symbol vs[]={a,b};
  for(unsigned i=0;i<2;++i) {
    Symbol equality=eq_value(v,vs[i]),m=term(boolean.And,k,equality);
    Theorem near=topology_strict_weak(input,delta,r[i],logic_extract(m,term(lt,input,delta)),logic_from_truth(m,min_bound(r[0],r[1],i!=0)));
    Theorem estimate=fol_all_eliminate(logic_weaken(m,logic_and_right(chosen[i])),u);
    estimate=logic_apply(estimate,topology_matched(bool_implications_conjoin(logic_extract(m,unary(real,u)),near),topology_application(get_thm(estimate)->y,boolean.Impl).x));
    Theorem vu=topology_equal_chain(logic_weaken(m,values),logic_extract(m,equality));
    Theorem vc=logic_weaken(m,center);if(i)vc=topology_equal_chain(vc,logic_extract(m,eq_value(fc,gc)));
    Theorem change=topology_guarded_argument(d,vu,term(apply,curve,c),false);
    change=topology_equal_chain(change,topology_guarded_argument(d,vc,vs[i],true));
    branches[i]=logic_eq_rewrite(estimate,topology_guarded_argument(lt,logic_eq_symmetry(change),e,false));
  }
  Theorem close=logic_or_cases(cases,branches[0],branches[1]);
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem exists=fol_exists_intro(eps.y,delta,bool_implications_conjoin(bool_implications_conjoin(typed,positive),all));
  Theorem result=logic_rewrite_reverse(fol_all_intro(every,logic_curry(exists)),def);
  topology_uniform_end(folds);return result;
}

/* A strict difference comparison cancels its common translation. These are
 * small shared order recipes, not per-curve expansions of arithmetic. */
static Theorem difference_cancel_schema(Symbol a,Symbol b,Symbol c) {
  Symbol sub=require_real_sub(topology_state),lt=require_real_less(topology_state),g=term(lt,term(sub,a,c),term(sub,b,c));
  Theorem result=strict_add(term(sub,a,c),term(sub,b,c),c,logic_assume(g));
  result=logic_rewrite(result,proof_congruence(lt,subtract_add_cancel(a,c),subtract_add_cancel(b,c)));
  return logic_rewrite(result,real_comparison_inputs_normalized(topology_state,lt,a,b));
}
static Theorem difference_cancel(Symbol a,Symbol b,Symbol c,Theorem order) {
  const ProofRecipe r={.library=true,.name="topology strict difference cancellation.v1",.arity=3,.derive=difference_cancel_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);return bool_implication_transitive(topology_matched(order,get_thm(law)->x),law);
}
static Theorem strict_negation_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol neg=require_real_neg(topology_state),le=require_real_le(topology_state),lt=require_real_less(topology_state),na=unary(neg,a),nb=unary(neg,b);
  Symbol g=term(lt,a,b),bad=term(le,na,nb),h=term(boolean.And,g,bad);
  Theorem reverse=real_order_negated(topology_state,na,nb,logic_extract(h,bad));
  reverse=logic_rewrite(reverse,proof_congruence(le,real_negation_twice(topology_state,b),real_negation_twice(topology_state,a)));
  reverse=logic_rewrite(reverse,real_comparison_inputs_normalized(topology_state,le,b,a));
  Theorem contradiction=logic_contradiction(reverse,logic_rewrite(logic_extract(h,g),topology_opened(lt,a,b)),boolean.False);
  return logic_rewrite_reverse(topology_negate_after_contradiction(contradiction),topology_opened(lt,nb,na));
}
static Theorem strict_negation(Symbol a,Symbol b,Theorem order) {
  const ProofRecipe r={.library=true,.name="topology strict negation.v1",.arity=3,.derive=strict_negation_schema};
  Theorem law=proof_recipe_apply(&r,a,b,Y);return bool_implication_transitive(topology_matched(order,get_thm(law)->x),law);
}
Theorem topology_paste_selection(Symbol test,Symbol a,Symbol b,bool yes) {
  Symbol guard=yes?test:unary(boolean.Not,test);ConditionalEquation selected;
  if(yes)selected=conditional_selection(guard,ite(test,a,b),a,topology_chain(ite_same_then(test,a,b,a),ite_diagonal(test,a)));
  else {
    Theorem t=ite_rewrite(proof_refl(guard),proof_symm(ite_swap(test,b,a)),proof_refl(b));
    t=topology_chain(t,ite_same_then(guard,b,a,b));t=topology_chain(t,ite_diagonal(guard,b));
    selected=conditional_selection(guard,ite(test,a,b),b,t);
  }
  return conditional_predicate_with_round(selected,logic_proposition(guard));
}
/* Apply the same epsilon proof on either side, keeping the two curve bodies
 * opaque. The radius is min(original radius, distance to the cut). */
static Theorem glue_continuous_side(Symbol pair,Symbol cut,Symbol t,Theorem at,Theorem side,bool right) {
  Symbol guard=get_thm(at)->x,c=unary(require_to_real(topology_state),cut),f=unary(right?boolean.P1:boolean.P0,pair),curve=term(require_glue_curve(topology_state),pair,cut);
  Symbol atop=require_real_complex_continuous_at(topology_state),lt=require_real_less(topology_state),sub=require_real_sub(topology_state),neg=require_real_neg(topology_state),abs=require_real_abs(topology_state),min=require_real_min(topology_state),real=require_real(topology_state),apply=require_graph_apply(topology_state),d=require_plane_distance(topology_state);
  Symbol small=right?c:t,large=right?t:c,gap=term(sub,large,small);
  Theorem positive=strict_add(small,large,unary(neg,small),side);
  positive=logic_rewrite(positive,proof_congruence(lt,real_eq("real-add-inverse",small,small),proof_symm(topology_opened(sub,large,small))));
  Theorem def=topology_opened(atop,curve,t),original=logic_rewrite(at,topology_opened(atop,f,t));Symbol every=get_thm(def)->f,e=fol_witness(every,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,guard,eps.x);
  Theorem ex=logic_apply(fol_all_eliminate(logic_weaken(h,original),e),logic_extract(h,eps.x));Symbol radius=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
  Symbol delta=term(min,radius,gap);
  Theorem dp=min_positive(radius,gap,logic_and_right(logic_and_left(chosen)),logic_weaken(h,positive));
  Theorem dr=logic_from_truth(h,real_truth(topology_state,"real-min-valid",radius,gap));
  ThmBody target=topology_application(get_thm(fol_evaluate(delta,fol_body(eps.y,true)))->f,boolean.And);Symbol allu=target.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);Symbol k=term(boolean.And,h,ua.x),difference=term(sub,u,t),input=unary(abs,difference);
  Theorem close=logic_extract(k,term(lt,input,delta));
  Theorem near=topology_strict_weak(input,delta,radius,close,logic_from_truth(k,min_bound(radius,gap,false)));
  Theorem estimate=fol_all_eliminate(logic_weaken(k,logic_and_right(chosen)),u);
  estimate=logic_apply(estimate,topology_matched(bool_implications_conjoin(logic_extract(k,unary(real,u)),near),topology_application(get_thm(estimate)->y,boolean.Impl).x));
  Theorem boundary=topology_strict_weak(input,delta,gap,close,logic_from_truth(k,min_bound(radius,gap,true)));
  Symbol signed_difference=right?unary(neg,difference):difference;
  Theorem one=topology_weak_strict(signed_difference,input,gap,logic_from_truth(k,abs_bound(difference,right)),boundary);
  if(right) {
    one=logic_rewrite(one,proof_congruence(lt,subtract_swap(u,t),proof_refl(gap)));
    one=strict_negation(term(sub,t,u),term(sub,t,c),one);
    one=logic_rewrite(one,proof_congruence(lt,subtract_swap(t,c),subtract_swap(t,u)));
    one=difference_cancel(c,u,t,one);
  } else one=difference_cancel(u,c,t,one);
  Theorem values[2];Symbol pts[]={u,t};
  for(unsigned i=0;i<2;++i) {
    Symbol p=pts[i],test=term(require_real_le(topology_state),p,c),a=term(apply,unary(boolean.P0,pair),p),b=term(apply,unary(boolean.P1,pair),p);
    Theorem order=i?logic_weaken(k,side):one;
    Theorem condition=right?logic_rewrite(order,topology_opened(lt,c,p)):topology_strict_to_weak(p,c,order);
    Theorem selected=bool_implication_transitive(condition,topology_paste_selection(test,a,b,!right));
    values[i]=topology_implication("glue-value",pair,term(boolean.Pair,cut,p),logic_extract(k,unary(real,p)));
    values[i]=topology_equal_chain(values[i],selected);
  }
  Theorem change=topology_guarded_argument(d,values[0],term(apply,curve,t),false);
  change=topology_equal_chain(change,topology_guarded_argument(d,values[1],term(apply,f,u),true));
  estimate=logic_eq_rewrite(estimate,topology_guarded_argument(lt,logic_eq_symmetry(change),e,false));
  Theorem all=fol_all_intro(allu,logic_curry(estimate));
  Theorem exists=fol_exists_intro(eps.y,delta,bool_implications_conjoin(bool_implications_conjoin(dr,dp),all));
  return logic_rewrite_reverse(fol_all_intro(every,logic_curry(exists)),def);
}
static Theorem continuous_glue(void) {
  require_topology_theorem(topology_state,jordan_challenge("glue-map"));require_topology_theorem(topology_state,jordan_challenge("continuous-glue-cut"));
  proximity_prepare();
  const char *deps[]={"real-normalize","real-normalize-valid","real-le-antisymmetric","real-min-valid","real-le-linear","real-le-min","real-min-comm"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],negfold;topology_uniform_scopes(folds);Symbol neg=require_real_neg(topology_state);proof_recipes_add_constructor(neg);fol_fold_begin(&negfold,neg);
  Symbol f=unary(boolean.P0,X),g=unary(boolean.P1,X),c=unary(require_to_real(topology_state),Y),curve=term(require_glue_curve(topology_state),X,Y),apply=require_graph_apply(topology_state),continuous=require_real_complex_continuous(topology_state),at=require_real_complex_continuous_at(topology_state),real=require_real(topology_state),lt=require_real_less(topology_state);
  Symbol fc=term(apply,f,c),gc=term(apply,g,c),guard=term(boolean.And,term(boolean.And,unary(continuous,f),unary(continuous,g)),eq_value(fc,gc));
  Theorem first=logic_rewrite(logic_extract(guard,unary(continuous,f)),topology_opened(continuous,f,f));
  Theorem second=logic_rewrite(logic_extract(guard,unary(continuous,g)),topology_opened(continuous,g,g));
  Theorem typed=topology_implication("glue-map",X,Y,bool_implications_conjoin(logic_and_left(first),logic_and_left(second)));
  Theorem def=topology_opened(continuous,curve,curve);Symbol every=topology_application(get_thm(def)->f,boolean.And).y,t=fol_witness(every,false),h=term(boolean.And,guard,unary(real,t));
  Theorem af=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(first)),t),logic_extract(h,unary(real,t)));
  Theorem ag=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(second)),t),logic_extract(h,unary(real,t)));
  Symbol below=term(lt,t,c),above=term(lt,c,t),no=term(boolean.And,h,unary(boolean.Not,below));
  Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(below))),branches[2];Symbol left=term(boolean.And,h,below);
  branches[0]=glue_continuous_side(X,Y,t,logic_weaken(left,af),logic_extract(left,below),false);
  Theorem more=logic_from_truth(no,proof_symm(bool_or_complement(above))),other[2];Symbol right=term(boolean.And,no,above);
  other[0]=glue_continuous_side(X,Y,t,logic_weaken(right,ag),logic_extract(right,above),true);
  Symbol equal=term(boolean.And,no,unary(boolean.Not,above));
  Theorem tc=logic_rewrite(logic_extract(equal,unary(boolean.Not,above)),not_less(c,t));
  Theorem ct=logic_rewrite(logic_extract(equal,unary(boolean.Not,below)),not_less(t,c));
  Theorem same=logic_rewrite(bool_implications_conjoin(tc,ct),real_eq("real-le-antisymmetric",t,c));
  Theorem cr=logic_from_truth(equal,real_truth(topology_state,"real-normalize-valid",Y,Y));
  same=logic_eq_rewrite(same,topology_guarded_argument(equality_axioms.Eq,real_fixed(t,logic_extract(equal,unary(real,t))),unary(require_to_real(topology_state),c),false));
  same=logic_eq_rewrite(same,topology_guarded_argument(equality_axioms.Eq,real_fixed(c,cr),t,true));
  Theorem atc[2],sources[]={first,second};
  for(unsigned i=0;i<2;++i)atc[i]=logic_apply(fol_all_eliminate(logic_weaken(equal,logic_and_right(sources[i])),c),cr);
  other[1]=topology_implication("continuous-glue-cut",X,Y,bool_implications_conjoin(bool_implications_conjoin(atc[0],atc[1]),logic_extract(equal,eq_value(fc,gc))));
  other[1]=logic_eq_rewrite(other[1],topology_guarded_argument(at,logic_eq_symmetry(same),curve,true));
  branches[1]=logic_or_cases(more,other[0],other[1]);
  Theorem everywhere=fol_all_intro(every,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,everywhere),get_thm(def)->f),def);
  fol_fold_end(&negfold);topology_uniform_end(folds);return result;
}

static Theorem continuous_concat(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-glue"));
  require_topology_theorem(topology_state,jordan_challenge("continuous-affine-reparam"));require_topology_theorem(topology_state,jordan_challenge("affine-value"));
  require_topology_theorem(topology_state,jordan_challenge("compose-value"));
  require_topology_theorem(topology_state,jordan_challenge("unit-midpoint"));
  const char *deps[]={"real-add-valid","real-inv-valid","real-mul-one","real-mul-comm","real-add-zero","real-add-inverse"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6];topology_uniform_scopes(folds);Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),neg=require_real_neg(topology_state),inv=require_real_inv(topology_state),ops[]={mul,neg,inv,require_affine_parameter(topology_state),require_compose_curve(topology_state),require_glue_curve(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol one=boolean.True,z=boolean.False,two=term(add,one,one),half=unary(inv,two),minusone=unary(neg,one),affine=require_affine_parameter(topology_state),compose=require_compose_curve(topology_state),apply=require_graph_apply(topology_state),cont=require_real_complex_continuous(topology_state);
  Symbol fs[]={X,Y},offsets[]={z,minusone},parameters[2],curves[2];
  Symbol guard=term(boolean.And,term(boolean.And,unary(cont,X),unary(cont,Y)),eq_value(term(apply,X,one),term(apply,Y,z)));
  Theorem midpoint=logic_from_truth(guard,topology_truth("unit-midpoint",X,Y));
  Theorem cancel=logic_and_right(logic_and_right(logic_and_right(midpoint)));
  Theorem hr=logic_and_left(midpoint),normalized=real_fixed(half,hr),continuous[2],values[2];
  Symbol endpoints[]={one,z};
  for(unsigned i=0;i<2;++i) {
    parameters[i]=term(affine,two,offsets[i]);curves[i]=term(compose,fs[i],parameters[i]);
    continuous[i]=topology_implication("continuous-affine-reparam",fs[i],term(boolean.Pair,two,offsets[i]),logic_extract(guard,unary(cont,fs[i])));
    Theorem affinevalue=topology_implication("affine-value",term(boolean.Pair,two,offsets[i]),half,hr);
    affinevalue=topology_equal_chain(affinevalue,topology_guarded_argument(add,cancel,offsets[i],false));
    Theorem reduction=i?real_eq("real-add-inverse",one,one):topology_chain(real_eq("real-add-zero",one,one),real_one_normalized(topology_state));
    affinevalue=topology_equal_chain(affinevalue,topology_exact_under(guard,reduction));
    values[i]=topology_implication("compose-value",term(boolean.Pair,fs[i],parameters[i]),half,hr);
    values[i]=topology_equal_chain(values[i],topology_guarded_argument(apply,affinevalue,fs[i],true));
    values[i]=topology_equal_chain(topology_guarded_argument(apply,normalized,curves[i],true),values[i]);
    values[i]=topology_matched(values[i],eq_value(term(apply,curves[i],unary(require_to_real(topology_state),half)),term(apply,fs[i],endpoints[i])));
  }
  Theorem meet=topology_equal_chain(values[0],logic_extract(guard,eq_value(term(apply,X,one),term(apply,Y,z))));
  meet=topology_equal_chain(meet,logic_eq_symmetry(values[1]));
  Theorem result=topology_implication("continuous-glue",term(boolean.Pair,curves[0],curves[1]),half,bool_implications_conjoin(bool_implications_conjoin(continuous[0],continuous[1]),meet));
  result=topology_matched(result,unary(cont,term(require_concat_curve(topology_state),X,Y)));
  for(int i=5;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);return result;
}

Theorem topology_strict_negation(Symbol a,Symbol b,Theorem strict) {return strict_negation(a,b,strict);}
