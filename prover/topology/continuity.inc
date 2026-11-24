/* Continuous maps are set graphs. Keep graph evaluation and topology
 * boundaries named; the number representations do not enter this proof. */

static Theorem distance_self(Symbol x) {
  Symbol to=require_to_cpx(topology_state),d=require_plane_distance(topology_state);
  Theorem reflexive=proof_equation(eq_introduce(proof_refl(unary(to,x))));
  Theorem same=topology_exact_truth(topology_truth("distance-zero",x,x));
  Theorem zero=topology_chain(reflexive,proof_symm(same));
  return eq_eliminate(proof_as_application(zero,equality_axioms.Eq,term(d,x,x),boolean.False));
}
static Theorem real_member(Theorem valid,Symbol x) {
  return logic_rewrite_reverse(valid,real_eq("real-set-membership",x,x));
}
static Theorem real_graph_value(Symbol body,Symbol x,Theorem valid) {
  Symbol reals=require_real_set(topology_state);
  Theorem law=fun_graph_value(topology_state,reals,body,x);
  Theorem applied=bool_implication_transitive(real_member(valid,x),law);
  Theorem result=topology_equal_chain(applied,topology_exact_under(get_thm(valid)->x,fol_value(x,body)));
  Symbol graph=fun_graph(topology_state,reals,body);
  return topology_equal_chain(topology_exact_under(get_thm(valid)->x,topology_opened(require_graph_apply(topology_state),graph,x)),result);
}
static Theorem constant_graph_value(Symbol value,Symbol x,Theorem valid) {
  return real_graph_value(ctx_lift(value),x,valid);
}
static Theorem constant_graph_map(Symbol value,Theorem complex_member) {
  Symbol reals=require_real_set(topology_state),complexes=require_complex_set(topology_state),body=ctx_lift(value);
  Symbol graph=fun_graph(topology_state,reals,body),image=set_image(reals,body);
  Symbol w=set_subset_witness(image,complexes),g=term(boolean.And,boolean.True,set_in(w,image));
  Theorem ex=logic_rewrite(logic_extract(g,set_in(w,image)),set_image_membership(w,reals,body));
  Theorem at=logic_and_right(fol_exists_eliminate(ex));
  at=topology_matched(at,term(equality_axioms.Eq,w,value));
  Theorem change=topology_guarded_argument(sets.In,logic_eq_symmetry(at),complexes,false);
  Theorem member=logic_eq_rewrite(logic_from_truth(g,complex_member),change);
  Theorem subset=logic_close(set_subset_intro(image,complexes,logic_curry(member)));
  Theorem range=topology_exact_truth(fun_graph_range(topology_state,reals,body));
  subset=topology_chain(subset,proof_congruence(sets.Subset,proof_symm(range),proof_refl(complexes)));
  Theorem result=bool_implications_conjoin(logic_from_truth(boolean.True,fun_graph_function(topology_state,reals,body)),
    bool_implications_conjoin(logic_from_truth(boolean.True,fun_graph_domain(topology_state,reals,body)),logic_from_truth(boolean.True,subset)));
  return topology_chain(logic_close(result),proof_symm(topology_opened(require_real_complex_map(topology_state),graph,graph)));
}
static Theorem continuous_constant(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-zero"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize-valid"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  Theorem positive_one=real_one_positive(topology_state);
  Symbol constant=require_constant_curve(topology_state),to=require_to_cpx(topology_state),continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state);
  Symbol real=require_real(topology_state),lt=require_real_less(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),v=unary(to,X),one=boolean.True;
  Symbol ops[]={to,atop,real,lt,d,apply,require_real_abs(topology_state),require_real_sub(topology_state)};FolFold folds[8];
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol graph=fun_graph(topology_state,require_real_set(topology_state),ctx_lift(v));
  Theorem cm=topology_chain(complex_truth(topology_state,"cpx-normalize-valid",X,X),proof_symm(complex_equation(topology_state,"cpx-set-membership",v,v)));
  Theorem typed=constant_graph_map(v,cm);
  Theorem outer=topology_opened(continuous,graph,graph);Symbol every=topology_application(get_thm(outer)->f,boolean.And).y;
  Symbol t=fol_witness(every,false),g=term(boolean.And,boolean.True,unary(real,t));
  Theorem localdef=topology_opened(atop,graph,t);Symbol epsall=get_thm(localdef)->f,e=fol_witness(epsall,false);
  Theorem eps_eval=fol_evaluate(e,fol_body(epsall,false));ThmBody eps=topology_application(get_thm(eps_eval)->f,boolean.Impl);
  Symbol h=term(boolean.And,g,eps.x),exists=eps.y;
  Theorem delta_eval=fol_evaluate(one,fol_body(exists,true));ThmBody delta=topology_application(get_thm(delta_eval)->f,boolean.And);
  Symbol allu=delta.y,u=fol_witness(allu,false);
  Theorem u_eval=fol_evaluate(u,fol_body(allu,false));ThmBody ua=topology_application(get_thm(u_eval)->f,boolean.Impl);
  Symbol k=term(boolean.And,h,ua.x);
  Theorem vu=constant_graph_value(v,u,logic_extract(k,unary(real,u)));
  Theorem vt=constant_graph_value(v,t,logic_extract(k,unary(real,t)));
  Theorem distance=topology_guarded_argument(d,vu,term(apply,graph,t),false);
  distance=topology_equal_chain(distance,topology_guarded_argument(d,vt,v,true));
  distance=topology_equal_chain(distance,topology_exact_under(k,distance_self(v)));
  Theorem change=topology_guarded_argument(lt,distance,e,false);
  Theorem close=logic_eq_rewrite(logic_extract(k,term(lt,boolean.False,e)),logic_eq_symmetry(change));
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem realone=topology_chain(real_truth(topology_state,"real-normalize-valid",one,one),proof_diagonal_congruence(real,real_one_normalized(topology_state)));
  Theorem radius=bool_implications_conjoin(logic_from_truth(h,realone),logic_from_truth(h,positive_one));
  Theorem exist=fol_exists_intro(exists,one,bool_implications_conjoin(radius,all));
  Theorem at=fol_all_intro(epsall,logic_curry(exist));at=logic_rewrite_reverse(at,localdef);
  Theorem everywhere=fol_all_intro(every,logic_curry(at));
  Theorem result=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),everywhere));
  result=topology_chain(result,proof_symm(outer));
  result=topology_chain(result,proof_diagonal_congruence(continuous,proof_symm(topology_opened(constant,X,X))));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
/* The complete epsilon--delta wrapper is independent of how the graph is
 * constructed. A nonexpansive bound permits the exact witness delta=epsilon. */
static Theorem continuous_nonexpansive(void) {
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  Symbol nonexp=require_real_complex_nonexpansive(topology_state),continuous=require_real_complex_continuous(topology_state),atop=require_real_complex_continuous_at(topology_state);
  Symbol real=require_real(topology_state),lt=require_real_less(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Symbol ops[]={atop,real,lt,d,apply,abs,sub,require_real_le(topology_state)};FolFold folds[8];
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol premise=unary(nonexp,X);
  Theorem given=logic_rewrite(logic_assume(premise),topology_opened(nonexp,X,X));
  Theorem typed=logic_and_left(given),bound=logic_and_right(given);
  Theorem outer=topology_opened(continuous,X,X);Symbol every=topology_application(get_thm(outer)->f,boolean.And).y;
  Symbol t=fol_witness(every,false),g=term(boolean.And,premise,unary(real,t));
  Theorem localdef=topology_opened(atop,X,t);Symbol epsall=get_thm(localdef)->f,e=fol_witness(epsall,false);
  ThmBody eps=topology_application(get_thm(fol_evaluate(e,fol_body(epsall,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,eps.x),exists=eps.y;
  ThmBody delta=topology_application(get_thm(fol_evaluate(e,fol_body(exists,true)))->f,boolean.And);
  Symbol allu=delta.y,u=fol_witness(allu,false);
  ThmBody ua=topology_application(get_thm(fol_evaluate(u,fol_body(allu,false)))->f,boolean.Impl);
  Symbol k=term(boolean.And,h,ua.x),input=unary(abs,term(sub,u,t)),output=term(d,term(apply,X,u),term(apply,X,t));
  Theorem law=fol_all_eliminate(logic_weaken(k,bound),term(boolean.Pair,u,t));
  Theorem realparts=bool_implications_conjoin(logic_extract(k,unary(real,u)),logic_extract(k,unary(real,t)));
  ThmBody implication=topology_application(get_thm(law)->y,boolean.Impl);
  Theorem estimate=logic_apply(law,topology_matched(realparts,implication.x));
  Theorem close=topology_weak_strict(output,input,e,estimate,logic_extract(k,term(lt,input,e)));
  Theorem all=fol_all_intro(allu,logic_curry(close));
  Theorem exist=fol_exists_intro(exists,e,bool_implications_conjoin(logic_extract(h,eps.x),all));
  Theorem at=logic_rewrite_reverse(fol_all_intro(epsall,logic_curry(exist)),localdef);
  Theorem everywhere=fol_all_intro(every,logic_curry(at));
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(typed,everywhere),get_thm(outer)->f),outer);
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem distance_real_axis(void) {
  Symbol to=require_to_real(topology_state),sub=require_real_sub(topology_state),max=require_real_max(topology_state),abs=require_real_abs(topology_state);
  Symbol a=unary(to,X),b=unary(to,Y),z=boolean.False,delta=term(sub,X,Y),ad=unary(abs,delta);
  Theorem re=proof_congruence(sub,complex_equation(topology_state,"cpx-real-projection",X,X),complex_equation(topology_state,"cpx-real-projection",Y,Y));
  re=topology_chain(re,real_sub_inputs_normalized(topology_state,X,Y));
  Theorem im=proof_congruence(sub,complex_equation(topology_state,"cpx-real-imag-zero",X,X),complex_equation(topology_state,"cpx-real-imag-zero",Y,Y));
  im=topology_chain(im,topology_chain(real_subtract_zero(topology_state,z),zero_normalized()));
  im=topology_chain(proof_diagonal_congruence(abs,im),abs_zero_value());
  Theorem result=topology_chain(distance_coordinates(a,b),proof_congruence(max,proof_diagonal_congruence(abs,re),im));
  Theorem selected=topology_chain(abs_nonnegative(delta),topology_opened(require_real_le(topology_state),z,ad));
  selected=topology_exact_truth(selected);
  selected=topology_chain(selected,abs_normalized(delta));
  result=topology_chain(result,real_eq("real-max-comm",ad,z));
  return proof_equation(eq_introduce(topology_chain(result,selected)));
}

static Theorem real_axis_map(Symbol body) {
  Symbol reals=require_real_set(topology_state),complexes=require_complex_set(topology_state),to=require_to_real(topology_state);
  Symbol graph=fun_graph(topology_state,reals,body),image=set_image(reals,body),w=set_subset_witness(image,complexes);
  Symbol g=term(boolean.And,boolean.True,set_in(w,image));
  Theorem ex=logic_rewrite(logic_extract(g,set_in(w,image)),set_image_membership(w,reals,body));
  Symbol q=fol_witness(get_thm(ex)->y,true);Theorem at=fol_exists_eliminate(ex);
  Theorem eq=topology_matched(logic_and_right(at),term(equality_axioms.Eq,w,unary(to,q)));
  Theorem valid=topology_chain(complex_truth(topology_state,"cpx-real",q,q),proof_symm(complex_equation(topology_state,"cpx-set-membership",unary(to,q),unary(to,q))));
  Theorem member=logic_eq_rewrite(logic_from_truth(g,valid),topology_guarded_argument(sets.In,logic_eq_symmetry(eq),complexes,false));
  Theorem subset=logic_close(set_subset_intro(image,complexes,logic_curry(member)));
  subset=topology_chain(subset,proof_congruence(sets.Subset,proof_symm(topology_exact_truth(fun_graph_range(topology_state,reals,body))),proof_refl(complexes)));
  Theorem result=bool_implications_conjoin(logic_from_truth(boolean.True,fun_graph_function(topology_state,reals,body)),
    bool_implications_conjoin(logic_from_truth(boolean.True,fun_graph_domain(topology_state,reals,body)),logic_from_truth(boolean.True,subset)));
  return topology_chain(logic_close(result),proof_symm(topology_opened(require_real_complex_map(topology_state),graph,graph)));
}
static Theorem nonexpansive_real_axis(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-real-axis"));
  require_complex_theorem(topology_state,complex_challenge("cpx-real"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  require_real_theorem(topology_state,real_challenge("real-set-membership"));
  Symbol axis=require_real_axis_curve(topology_state),nonexp=require_real_complex_nonexpansive(topology_state),to=require_to_real(topology_state);
  Symbol real=require_real(topology_state),d=require_plane_distance(topology_state),apply=require_graph_apply(topology_state),le=require_real_le(topology_state),abs=require_real_abs(topology_state),sub=require_real_sub(topology_state);
  Symbol ops[]={to,real,d,apply,le,abs,sub};FolFold folds[7];
  fol_prove_constant(require_real_set(topology_state));fol_prove_constant(require_complex_set(topology_state));
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol body=unary(to,context.Bvar0),graph=fun_graph(topology_state,require_real_set(topology_state),body);
  Theorem typed=real_axis_map(body),def=topology_opened(nonexp,graph,graph);
  Symbol every=topology_application(get_thm(def)->f,boolean.And).y,w=fol_witness(every,false),a=term(boolean.P0,w,w),b=term(boolean.P1,w,w);
  ThmBody instance=topology_application(get_thm(fol_evaluate(w,fol_body(every,false)))->f,boolean.Impl);
  Symbol g=term(boolean.And,boolean.True,instance.x),input=unary(abs,term(sub,a,b));
  Theorem va=real_graph_value(body,a,logic_extract(g,unary(real,a))),vb=real_graph_value(body,b,logic_extract(g,unary(real,b)));
  Theorem eq=topology_guarded_argument(d,va,term(apply,graph,b),false);
  eq=topology_equal_chain(eq,topology_guarded_argument(d,vb,unary(to,a),true));
  eq=topology_equal_chain(eq,topology_exact_under(g,topology_exact_truth(topology_truth("distance-real-axis",a,b))));
  Theorem refl=le_reflexive(input);
  Theorem order=logic_eq_rewrite(logic_from_truth(g,refl),topology_guarded_argument(le,logic_eq_symmetry(eq),input,false));
  Theorem all=fol_all_intro(every,logic_curry(order));
  Theorem result=topology_chain(logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,typed),all)),proof_symm(def));
  result=topology_chain(result,proof_diagonal_congruence(nonexp,proof_symm(topology_opened(axis,X,Y))));
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem continuous_real_axis(void) {
  require_topology_theorem(topology_state,jordan_challenge("nonexpansive-real-axis"));
  require_topology_theorem(topology_state,jordan_challenge("continuous-nonexpansive"));
  Symbol axis=require_real_axis_curve(topology_state);
  Theorem law=topology_truth("continuous-nonexpansive",axis,axis);
  ThmBody implication=topology_application(get_thm(law)->f,boolean.Impl);
  return logic_close(bool_implication_transitive(logic_from_truth(boolean.True,topology_truth("nonexpansive-real-axis",X,Y)),
    proof_as_application(law,boolean.Impl,implication.x,implication.y)));
}

static Theorem ball_real_axis(void) {
  require_topology_theorem(topology_state,jordan_challenge("distance-real-axis"));
  require_complex_theorem(topology_state,complex_challenge("cpx-real"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  Symbol a=term(boolean.P0,X,X),b=term(boolean.P1,X,X),to=require_to_real(topology_state),lt=require_real_less(topology_state);
  Symbol p=unary(to,a),q=unary(to,b);
  Theorem member=ball_membership(p,q,Y);
  Theorem valid=topology_chain(complex_truth(topology_state,"cpx-real",a,a),proof_symm(complex_equation(topology_state,"cpx-set-membership",p,p)));
  Theorem distance=topology_exact_truth(topology_truth("distance-real-axis",a,b));
  member=topology_chain(member,proof_congruence(boolean.And,proof_symm(valid),proof_congruence(lt,distance,proof_refl(Y))));
  ThmBody conjunction=topology_application(get_thm(member)->f,boolean.And);
  member=topology_chain(member,proof_equation(proof_instantiate(boolean.commutative,boolean.True,conjunction.y)));
  return eq_introduce(topology_chain(member,proof_symm(proof_equation(proof_instantiate(boolean.identity,conjunction.y,Y)))));
}

Theorem topology_distance_self(Symbol x){return distance_self(x);}
