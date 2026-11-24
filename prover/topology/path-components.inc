static Theorem curve_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("interval-endpoints"));
  FolFold folds[12],extra[2];topology_uniform_scopes(folds);
  Symbol image=require_curve_image(topology_state),on=require_curve_image_on(topology_state),ops[]={image,on},unit=require_real_unit_interval(topology_state),interval=require_real_interval(topology_state),z=boolean.False,one=boolean.True;
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Theorem bounds=topology_strict_to_weak(z,one,logic_from_truth(boolean.True,real_one_positive(topology_state)));
  Theorem ends=topology_implication("interval-endpoints",z,one,bounds),values[2];Symbol points[]={z,one};
  Theorem intervaldef=topology_chain(topology_opened(interval,z,one),proof_symm(topology_opened(unit,X,Y)));
  Theorem imagedef=topology_chain(topology_opened(image,X,X),proof_symm(topology_opened(on,X,unit)));
  for(unsigned i=0;i<2;++i){
    Theorem member=i?logic_and_right(ends):logic_and_left(ends);
    Theorem change=proof_congruence(sets.In,i?real_one_normalized(topology_state):zero_normalized(),intervaldef);
    member=logic_rewrite(topology_matched(member,get_thm(change)->out),change);
    values[i]=curve_image_intro(X,unit,points[i],member);
    values[i]=logic_rewrite(values[i],proof_congruence(sets.In,proof_refl(term(require_graph_apply(topology_state),X,points[i])),proof_symm(imagedef)));
  }
  Theorem result=logic_close(bool_implications_conjoin(values[0],values[1]));fol_fold_end(extra+1);fol_fold_end(extra);topology_uniform_end(folds);return result;
}
static Theorem path_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("curve-endpoints"));
  FolFold folds[8];path_scopes(folds);Symbol path=require_path_in(topology_state),g=term(path,X,Y),image=unary(require_curve_image(topology_state),X),apply=require_graph_apply(topology_state);
  Theorem subset=logic_and_right(logic_rewrite(logic_assume(g),topology_opened(path,X,Y)));
  Theorem ends=logic_from_truth(g,topology_truth("curve-endpoints",X,X));
  Theorem a=topology_subset_member(term(apply,X,boolean.False),image,Y,subset,logic_and_left(ends)),b=topology_subset_member(term(apply,X,boolean.True),image,Y,subset,logic_and_right(ends));
  Theorem result=bool_implications_conjoin(a,b);path_end(folds);return result;
}
static Theorem path_joined_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-endpoints"));
  FolFold folds[8];path_scopes(folds);Symbol joined=require_path_joined(topology_state),path=require_path_in(topology_state),apply=require_graph_apply(topology_state),g=term(joined,X,Y),a=unary(boolean.P0,X),b=unary(boolean.P1,X);
  Theorem ex=logic_rewrite(logic_assume(g),topology_opened(joined,X,Y));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,term(path,f,Y),term(boolean.And,eq_value(term(apply,f,boolean.False),a),eq_value(term(apply,f,boolean.True),b))));
  Theorem ends=topology_implication("path-endpoints",f,Y,logic_and_left(parts)),equalities=logic_and_right(parts);
  Theorem first=fol_eq_rewrite_bounded(logic_and_left(ends),topology_guarded_argument(sets.In,logic_and_left(equalities),Y,false),NULL);
  Theorem last=fol_eq_rewrite_bounded(logic_and_right(ends),topology_guarded_argument(sets.In,logic_and_right(equalities),Y,false),NULL);
  Theorem result=bool_implications_conjoin(first,last);path_end(folds);return result;
}
static Theorem path_joined_subset(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-subset"));
  /* This witness proof need not load any continuity theorem beforehand. */
  path_context_prepare();
  FolFold folds[8];path_scopes(folds);Symbol joined=require_path_joined(topology_state),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=term(boolean.And,term(joined,X,a),set_subset(a,b));
  Theorem ex=logic_rewrite(logic_extract(g,term(joined,X,a)),topology_opened(joined,X,a));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Theorem path=topology_implication("path-subset",f,Y,bool_implications_conjoin(logic_and_left(parts),logic_extract(g,set_subset(a,b))));
  Theorem def=topology_opened(joined,X,b),result=fol_exists_intro(get_thm(def)->f,f,bool_implications_conjoin(path,logic_and_right(parts)));
  result=logic_rewrite_reverse(result,def);path_end(folds);return result;
}
Theorem topology_component_member(Symbol p,Symbol a,Symbol s) {
  Theorem def=topology_opened(require_path_component(topology_state),a,s);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_congruence(sets.In,proof_refl(p),def),set_select_membership(p,sel.x,sel.y));
  result=topology_chain(result,proof_congruence(boolean.And,proof_refl(set_in(p,s)),fol_evaluate(p,sel.y)));
  return topology_chain(result,fol_equal(get_thm(result)->f,term(boolean.And,set_in(p,s),term(require_path_joined(topology_state),term(boolean.Pair,a,p),s))));
}
static Theorem path_component_subset(void) {
  FolFold folds[8];path_scopes(folds);
  Theorem def=topology_opened(require_path_component(topology_state),X,Y);ThmBody sel=topology_application(get_thm(def)->f,require_select(topology_state));
  Theorem result=topology_chain(proof_equation(set_select_subset(sel.x,sel.y)),proof_congruence(sets.Subset,proof_symm(def),proof_refl(Y)));
  path_end(folds);return result;
}
static Theorem path_component_self(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-joined-reflexive"));
  FolFold folds[8];path_scopes(folds);Symbol g=term(boolean.And,set_in(X,require_complex_set(topology_state)),set_in(X,Y));
  Theorem joined=topology_implication("path-joined-reflexive",X,Y,logic_assume(g));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(g,set_in(X,Y)),joined),topology_component_member(X,X,Y));
  path_end(folds);return result;
}
static Theorem path_component_equal(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-joined-symmetric"));require_topology_theorem(topology_state,jordan_challenge("path-joined-transitive"));
  FolFold folds[8],componentfold;path_scopes(folds);Symbol component=require_path_component(topology_state);proof_recipes_add_constructor(component);fol_fold_begin(&componentfold,component);
  Symbol joined=require_path_joined(topology_state),a=unary(boolean.P0,X),b=unary(boolean.P1,X),g=term(joined,X,Y),points[]={a,b},components[]={term(component,a,Y),term(component,b,Y)};Theorem directions[2];
  Theorem pairdef=topology_chain(topology_opened(joined,X,Y),proof_symm(topology_opened(joined,term(boolean.Pair,a,b),Y)));
  Theorem ab=logic_rewrite(logic_assume(g),pairdef);
  Theorem ba=topology_implication("path-joined-symmetric",X,Y,logic_assume(g));
  for(unsigned i=0;i<2;++i){
    Symbol p=set_subset_witness(components[i],components[1-i]),h=term(boolean.And,g,set_in(p,components[i]));
    Theorem parts=logic_rewrite(logic_extract(h,set_in(p,components[i])),topology_component_member(p,points[i],Y));
    Theorem premise=bool_implications_conjoin(logic_weaken(h,i?ab:ba),logic_and_right(parts));
    Theorem connected=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,points[1-i],points[i]),p),Y,premise);
    Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),connected),topology_component_member(p,points[1-i],Y));
    directions[i]=set_subset_intro(components[i],components[1-i],logic_curry(member));
  }
  Theorem result=logic_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(components[0],components[1]));
  fol_fold_end(&componentfold);path_end(folds);return result;
}
static Theorem path_connected(void) {
  const char *deps[]={"connected-by-subsets","path-image-connected","curve-endpoints"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[8],pcfold;path_scopes(folds);Symbol pc=require_path_connected(topology_state);proof_recipes_add_constructor(pc);fol_fold_begin(&pcfold,pc);
  Symbol g=unary(pc,X),joined=require_path_joined(topology_state),path=require_path_in(topology_state),apply=require_graph_apply(topology_state),image=require_curve_image(topology_state);
  Theorem given=logic_rewrite(logic_assume(g),topology_opened(pc,X,X));
  Theorem criterion=topology_truth("connected-by-subsets",X,X);ThmBody law=topology_application(get_thm(criterion)->f,boolean.Impl);Symbol all=topology_application(law.x,boolean.And).y,p=fol_witness(all,false),a=unary(boolean.P0,p),b=unary(boolean.P1,p);
  ThmBody pair=topology_application(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,pair.x);
  Theorem connects=fol_all_eliminate(logic_weaken(h,logic_and_right(given)),p);
  connects=logic_apply(connects,topology_matched(logic_extract(h,pair.x),topology_application(get_thm(connects)->y,boolean.Impl).x));
  connects=logic_rewrite(connects,topology_chain(topology_opened(joined,p,X),proof_symm(topology_opened(joined,term(boolean.Pair,a,b),X))));
  Theorem ex=logic_rewrite(connects,topology_opened(joined,term(boolean.Pair,a,b),X));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,term(path,f,X),term(boolean.And,eq_value(term(apply,f,boolean.False),a),eq_value(term(apply,f,boolean.True),b))));
  Theorem connected=topology_implication("path-image-connected",f,X,logic_and_left(parts));
  Theorem subset=logic_and_right(logic_rewrite(logic_and_left(parts),topology_opened(path,f,X)));
  Theorem ends=logic_from_truth(h,topology_truth("curve-endpoints",f,f)),equalities=logic_and_right(parts);Symbol im=unary(image,f);
  Theorem first=fol_eq_rewrite_bounded(logic_and_left(ends),topology_guarded_argument(sets.In,logic_and_left(equalities),im,false),NULL);
  Theorem last=fol_eq_rewrite_bounded(logic_and_right(ends),topology_guarded_argument(sets.In,logic_and_right(equalities),im,false),NULL);
  Theorem witness=fol_exists_intro(pair.y,im,bool_implications_conjoin(connected,bool_implications_conjoin(subset,bool_implications_conjoin(first,last))));
  Theorem every=fol_all_intro(all,logic_curry(witness));
  Theorem result=topology_implication("connected-by-subsets",X,X,bool_implications_conjoin(logic_and_left(given),every));
  fol_fold_end(&pcfold);path_end(folds);return result;
}
