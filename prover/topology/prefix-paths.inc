/* Prefix paths reuse affine composition. Only the parameter interval needs
 * new arithmetic; graph witnesses never expose the underlying encoding. */
static void prefix_scopes(FolFold folds[12],FolFold extra[6]) {
  topology_uniform_scopes(folds);Symbol ops[]={require_real_mul(topology_state),require_affine_parameter(topology_state),require_compose_curve(topology_state),require_prefix_curve(topology_state),require_curve_image(topology_state),require_curve_image_on(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
static void prefix_end(FolFold folds[12],FolFold extra[6]) {
  for(int i=5;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(folds);
}
static Theorem unit_product(void) {
  const char *deps[]={"real-min-mul-nonnegative","real-mul-valid","real-mul-one","real-mul-zero","real-mul-comm","real-normalize","real-le-transitive"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold folds[12],extra[6];prefix_scopes(folds,extra);
  Symbol unit=require_real_unit_interval(topology_state),g=term(boolean.And,set_in(X,unit),set_in(Y,unit)),mul=require_real_mul(topology_state),le=require_real_le(topology_state),z=boolean.False,one=boolean.True,v=term(mul,X,Y);
  Theorem xp=logic_rewrite(logic_extract(g,set_in(X,unit)),unit_interval_membership(X)),yp=logic_rewrite(logic_extract(g,set_in(Y,unit)),unit_interval_membership(Y));
  Theorem xb=logic_and_right(xp),yb=logic_and_right(yp),nonnegative=logic_and_left(yb);
  Theorem lower=real_order_multiply(topology_state,z,X,Y,logic_and_left(xb),nonnegative);
  Theorem zerotimes=topology_chain(real_eq("real-mul-comm",z,Y),real_eq("real-mul-zero",Y,Y));
  lower=logic_rewrite(lower,proof_congruence(le,zerotimes,proof_refl(v)));
  Theorem upper=real_order_multiply(topology_state,X,one,Y,logic_and_right(xb),nonnegative);
  Theorem oneY=topology_chain(real_eq("real-mul-comm",one,Y),real_eq("real-mul-one",Y,Y));
  Theorem simpl=topology_equal_chain(topology_exact_under(g,oneY),real_fixed(Y,logic_and_left(yp)));
  upper=logic_eq_rewrite(upper,topology_guarded_argument(le,simpl,v,true));
  upper=topology_transitive(v,Y,one,upper,logic_and_right(yb));
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-mul-valid",X,Y));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(valid,bool_implications_conjoin(lower,upper)),unit_interval_membership(v));
  prefix_end(folds,extra);return result;
}
static Theorem continuous_prefix(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-affine-reparam"));
  FolFold folds[12],extra[6];prefix_scopes(folds,extra);
  Symbol cont=require_real_complex_continuous(topology_state),prefix=require_prefix_curve(topology_state),g=unary(cont,X);
  Theorem result=topology_implication("continuous-affine-reparam",X,term(boolean.Pair,Y,boolean.False),logic_assume(g));
  result=logic_rewrite(result,proof_diagonal_congruence(cont,proof_symm(topology_opened(prefix,X,Y))));
  prefix_end(folds,extra);return result;
}
static Theorem prefix_value(void) {
  require_topology_theorem(topology_state,jordan_challenge("compose-value"));require_topology_theorem(topology_state,jordan_challenge("affine-value"));
  require_real_theorem(topology_state,real_challenge("real-add-zero"));require_real_theorem(topology_state,real_challenge("real-mul-valid"));
  FolFold folds[12],extra[6];prefix_scopes(folds,extra);
  Symbol f=unary(boolean.P0,X),t=unary(boolean.P1,X),g=unary(require_real(topology_state),Y),parameter=term(require_affine_parameter(topology_state),t,boolean.False),apply=require_graph_apply(topology_state),mul=require_real_mul(topology_state),v=term(mul,t,Y);
  Theorem value=topology_implication("compose-value",term(boolean.Pair,f,parameter),Y,logic_assume(g));
  Theorem av=topology_implication("affine-value",term(boolean.Pair,t,boolean.False),Y,logic_assume(g));
  Theorem simplify=topology_chain(real_eq("real-add-zero",v,v),real_operation_normalized(topology_state,mul,t,Y));
  av=topology_equal_chain(av,topology_exact_under(g,simplify));value=topology_equal_chain(value,topology_guarded_argument(apply,av,f,true));
  value=topology_equal_chain(topology_exact_under(g,proof_congruence(apply,topology_opened(require_prefix_curve(topology_state),f,t),proof_refl(Y))),value);
  prefix_end(folds,extra);return value;
}
static Theorem prefix_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("prefix-value"));require_real_theorem(topology_state,real_challenge("real-mul-zero"));require_real_theorem(topology_state,real_challenge("real-mul-one"));require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold folds[12],extra[6];prefix_scopes(folds,extra);
  Symbol g=unary(require_real(topology_state),Y),apply=require_graph_apply(topology_state),points[]={boolean.False,boolean.True};Theorem values[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=points[i];Theorem norm=i?real_one_normalized(topology_state):zero_normalized();
    Theorem valid=topology_chain(real_truth(topology_state,"real-normalize-valid",p,p),proof_diagonal_congruence(require_real(topology_state),norm));
    values[i]=topology_implication("prefix-value",term(boolean.Pair,X,Y),p,logic_from_truth(g,valid));
    Theorem reduction=topology_exact_under(g,real_eq(i?"real-mul-one":"real-mul-zero",Y,Y));
    if(i)reduction=topology_equal_chain(reduction,real_fixed(Y,logic_assume(g)));
    values[i]=topology_equal_chain(values[i],topology_guarded_argument(apply,reduction,X,true));
  }
  Theorem result=bool_implications_conjoin(values[0],values[1]);prefix_end(folds,extra);return result;
}
static Theorem prefix_image(void) {
  require_topology_theorem(topology_state,jordan_challenge("unit-product"));require_topology_theorem(topology_state,jordan_challenge("prefix-value"));
  FolFold folds[12],extra[6];prefix_scopes(folds,extra);
  Symbol prefix=require_prefix_curve(topology_state),curve=term(prefix,X,Y),on=require_curve_image_on(topology_state),image=require_curve_image(topology_state),unit=require_real_unit_interval(topology_state),apply=require_graph_apply(topology_state),g=set_in(Y,unit),from=term(on,curve,unit),to=term(on,X,unit);
  Symbol w=set_subset_witness(from,to),h=term(boolean.And,g,set_in(w,from));
  Theorem ex=logic_rewrite(logic_extract(h,set_in(w,from)),curve_image_member(w,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(w,term(apply,curve,t))));
  Theorem valid=logic_and_left(logic_rewrite(logic_and_left(parts),unit_interval_membership(t)));
  Theorem qm=topology_implication("unit-product",Y,t,bool_implications_conjoin(logic_extract(h,g),logic_and_left(parts)));Symbol q=term(require_real_mul(topology_state),Y,t);
  Theorem value=topology_implication("prefix-value",term(boolean.Pair,X,Y),t,valid);
  Theorem same=topology_equal_chain(logic_and_right(parts),value),member=curve_image_intro(X,unit,q,qm);
  member=logic_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(same),to,false));
  Theorem result=set_subset_intro(from,to,logic_curry(member));
  Theorem left=topology_chain(topology_opened(image,curve,curve),proof_symm(topology_opened(on,curve,unit))),right=topology_chain(topology_opened(image,X,X),proof_symm(topology_opened(on,X,unit)));
  result=logic_rewrite(result,proof_congruence(sets.Subset,proof_symm(left),proof_symm(right)));prefix_end(folds,extra);return result;
}
static Theorem path_prefix(void) {
  require_topology_theorem(topology_state,jordan_challenge("continuous-prefix"));require_topology_theorem(topology_state,jordan_challenge("prefix-image"));
  FolFold folds[8],pf;path_scopes(folds);Symbol prefix=require_prefix_curve(topology_state);proof_recipes_add_constructor(prefix);fol_fold_begin(&pf,prefix);
  Symbol path=require_path_in(topology_state),f=unary(boolean.P0,X),t=unary(boolean.P1,X),unit=require_real_unit_interval(topology_state),image=require_curve_image(topology_state),curve=term(prefix,f,t),g=term(boolean.And,term(path,f,Y),set_in(t,unit));
  Theorem given=logic_rewrite(logic_extract(g,term(path,f,Y)),topology_opened(path,f,Y));
  Theorem cont=topology_implication("continuous-prefix",f,t,logic_and_left(given));
  Theorem sub=topology_implication("prefix-image",f,t,logic_extract(g,set_in(t,unit)));
  sub=topology_subset_chain(unary(image,curve),unary(image,f),Y,sub,logic_and_right(given));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(cont,sub),topology_opened(path,curve,Y));fol_fold_end(&pf);path_end(folds);return result;
}
static Theorem path_image_joined(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-prefix"));require_topology_theorem(topology_state,jordan_challenge("prefix-endpoints"));
  FolFold folds[8],extra[3];path_scopes(folds);Symbol on=require_curve_image_on(topology_state),prefix=require_prefix_curve(topology_state),real=require_real(topology_state),ops[]={on,prefix,real};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol path=require_path_in(topology_state),image=require_curve_image(topology_state),joined=require_path_joined(topology_state),unit=require_real_unit_interval(topology_state),apply=require_graph_apply(topology_state),f=unary(boolean.P0,X),p=unary(boolean.P1,X),g=term(boolean.And,term(path,f,Y),set_in(p,unary(image,f)));
  Theorem imdef=topology_chain(topology_opened(image,f,f),proof_symm(topology_opened(on,f,unit)));
  Theorem member=logic_rewrite(logic_extract(g,set_in(p,unary(image,f))),proof_congruence(sets.In,proof_refl(p),imdef));
  Theorem ex=logic_rewrite(member,curve_image_member(p,f,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,set_in(t,unit),eq_value(p,term(apply,f,t))));
  Theorem valid=logic_and_left(logic_rewrite(logic_and_left(parts),unit_interval_membership(t)));
  Theorem prefixed=topology_implication("path-prefix",term(boolean.Pair,f,t),Y,bool_implications_conjoin(logic_extract(g,term(path,f,Y)),logic_and_left(parts)));
  Theorem ends=topology_implication("prefix-endpoints",f,t,valid),last=topology_equal_chain(logic_and_right(ends),logic_eq_symmetry(logic_and_right(parts)));
  Theorem def=topology_opened(joined,term(boolean.Pair,term(apply,f,boolean.False),p),Y);
  Theorem result=fol_exists_intro(get_thm(def)->f,term(prefix,f,t),bool_implications_conjoin(prefixed,bool_implications_conjoin(logic_and_left(ends),last)));
  result=logic_rewrite_reverse(result,def);for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  path_end(folds);return result;
}
static Theorem path_image_component(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-image-joined"));
  FolFold folds[8],cf;path_scopes(folds);Symbol component=require_path_component(topology_state);proof_recipes_add_constructor(component);fol_fold_begin(&cf,component);
  Symbol path=require_path_in(topology_state),image=unary(require_curve_image(topology_state),X),start=term(require_graph_apply(topology_state),X,boolean.False),c=term(component,start,Y),g=term(path,X,Y),p=set_subset_witness(image,c),h=term(boolean.And,g,set_in(p,image));
  Theorem joined=topology_implication("path-image-joined",term(boolean.Pair,X,p),Y,bool_implications_conjoin(logic_extract(h,g),logic_extract(h,set_in(p,image))));
  Theorem sub=logic_and_right(logic_rewrite(logic_extract(h,g),topology_opened(path,X,Y)));
  Theorem member=topology_subset_member(p,image,Y,sub,logic_extract(h,set_in(p,image)));
  member=logic_rewrite_reverse(bool_implications_conjoin(member,joined),topology_component_member(p,start,Y));
  Theorem result=set_subset_intro(image,c,logic_curry(member));fol_fold_end(&cf);path_end(folds);return result;
}
static Theorem path_component_path_connected(void) {
  const char *deps[]={"path-component-subset","path-component-equal","path-joined-symmetric","path-joined-transitive","path-image-component"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold folds[8],extra[2];path_scopes(folds);Symbol component=require_path_component(topology_state),pc=require_path_connected(topology_state),ops[]={component,pc};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol c=term(component,X,Y),complexes=require_complex_set(topology_state),g=set_subset(Y,complexes),joined=require_path_joined(topology_state),path=require_path_in(topology_state),apply=require_graph_apply(topology_state),image=require_curve_image(topology_state);
  Theorem sub=logic_from_truth(g,topology_truth("path-component-subset",X,Y));
  Theorem typed=topology_subset_chain(c,Y,complexes,sub,logic_assume(g));
  Theorem def=topology_opened(pc,c,c);Symbol every=topology_application(get_thm(def)->f,boolean.And).y,points=fol_witness(every,false),p=unary(boolean.P0,points),q=unary(boolean.P1,points);
  ThmBody at=topology_application(get_thm(fol_evaluate(points,fol_body(every,false)))->f,boolean.Impl);Symbol h=term(boolean.And,g,at.x);
  Theorem pparts=logic_rewrite(logic_extract(h,set_in(p,c)),topology_component_member(p,X,Y)),qparts=logic_rewrite(logic_extract(h,set_in(q,c)),topology_component_member(q,X,Y));
  Theorem backward=topology_implication("path-joined-symmetric",term(boolean.Pair,X,p),Y,logic_and_right(pparts));
  Theorem connection=topology_implication("path-joined-transitive",term(boolean.Pair,term(boolean.Pair,p,X),q),Y,bool_implications_conjoin(backward,logic_and_right(qparts)));
  Theorem ex=logic_rewrite(connection,topology_opened(joined,term(boolean.Pair,p,q),Y));Symbol f=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  parts=topology_matched(parts,term(boolean.And,term(path,f,Y),term(boolean.And,eq_value(term(apply,f,boolean.False),p),eq_value(term(apply,f,boolean.True),q))));
  Theorem contained=topology_implication("path-image-component",f,Y,logic_and_left(parts));
  Theorem first=logic_and_left(logic_and_right(parts));
  Theorem point_change=topology_guarded_argument(component,first,Y,false);
  contained=fol_eq_rewrite_bounded(contained,topology_guarded_argument(sets.Subset,point_change,unary(image,f),true),NULL);
  Theorem same=topology_implication("path-component-equal",term(boolean.Pair,X,p),Y,logic_and_right(pparts));
  contained=logic_eq_rewrite(contained,topology_guarded_argument(sets.Subset,logic_eq_symmetry(same),unary(image,f),true));
  Theorem continuous=logic_and_left(logic_rewrite(logic_and_left(parts),topology_opened(path,f,Y)));
  Theorem restricted=logic_rewrite_reverse(bool_implications_conjoin(continuous,contained),topology_opened(path,f,c));
  Theorem join_def=topology_opened(joined,points,c);
  Theorem witness=fol_exists_intro(get_thm(join_def)->f,f,bool_implications_conjoin(restricted,logic_and_right(parts)));
  witness=logic_rewrite_reverse(witness,join_def);
  Theorem all=fol_all_intro(every,logic_curry(witness));
  Theorem result=logic_rewrite_reverse(bool_implications_conjoin(typed,all),def);
  fol_fold_end(extra+1);fol_fold_end(extra);path_end(folds);return result;
}
static Theorem path_component_connected(void) {
  require_topology_theorem(topology_state,jordan_challenge("path-component-path-connected"));require_topology_theorem(topology_state,jordan_challenge("path-connected"));
  Symbol g=set_subset(Y,require_complex_set(topology_state)),c=term(require_path_component(topology_state),X,Y);
  Theorem path=topology_implication("path-component-path-connected",X,Y,logic_assume(g));
  return topology_implication("path-connected",c,c,path);
}
