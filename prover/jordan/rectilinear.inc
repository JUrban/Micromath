/* Rectilinear edges use the existing coordinate-segment interfaces. */
void topology_axis_scopes(FolFold folds[12],FolFold coordinate[8],FolFold extra[3]) {
  topology_coordinate_segment_scopes(folds,coordinate);
  Symbol ops[]={require_axis_curve(topology_state),require_axis_trace(topology_state),require_axis_aligned(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
}
void topology_axis_end(FolFold folds[12],FolFold coordinate[8],FolFold extra[3]) {
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  topology_coordinate_segment_end(folds,coordinate);
}
static Theorem axis_curve_continuous(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-segment-continuous"));
  require_topology_theorem(topology_state,jordan_challenge("vertical-segment-continuous"));
  FolFold folds[12],coordinate[8],extra[3];topology_axis_scopes(folds,coordinate,extra);
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state);
  Symbol rx=unary(re,X),ry=unary(re,Y),ix=unary(im,X),iy=unary(im,Y);
  Symbol c=eq_value(rx,ry),v=term(require_vertical_segment(topology_state),term(boolean.Pair,ix,iy),rx),h=term(require_horizontal_segment(topology_state),term(boolean.Pair,rx,ry),ix);
  Symbol cases=term(boolean.Or,c,unary(boolean.Not,c));
  Theorem alternatives=logic_from_truth(boolean.True,boolean_tautology(cases,1,&c)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol guard=term(boolean.And,boolean.True,i?unary(boolean.Not,c):c);
    Theorem selected=bool_implication_transitive(logic_and_right(logic_assume(guard)),topology_paste_selection(c,v,h,!i));
    selected=topology_equal_chain(topology_exact_under(guard,topology_opened(require_axis_curve(topology_state),X,Y)),selected);
    Theorem continuous=logic_from_truth(guard,topology_truth(i?"horizontal-segment-continuous":"vertical-segment-continuous",term(boolean.Pair,i?rx:ix,i?ry:iy),i?ix:rx));
    Symbol body=unary(require_real_complex_continuous(topology_state),context.Bvar0);
    branches[i]=logic_eq_rewrite(continuous,fol_predicate_congruence(logic_eq_symmetry(selected),body));
  }
  Theorem result=logic_close(logic_or_cases(alternatives,branches[0],branches[1]));
  topology_axis_end(folds,coordinate,extra);return result;
}
static Theorem axis_trace_property(bool compact) {
  require_topology_theorem(topology_state,jordan_challenge("axis-curve-continuous"));
  const char *name=compact?"continuous-curve-compact":"continuous-curve-image";
  require_topology_theorem(topology_state,jordan_challenge(name));
  FolFold folds[12],coordinate[8],extra[3];topology_axis_scopes(folds,coordinate,extra);
  Symbol curve=term(require_axis_curve(topology_state),X,Y),op=compact?require_plane_compact(topology_state):require_plane_connected(topology_state);
  Theorem result=logic_close(topology_implication(name,curve,curve,logic_from_truth(boolean.True,topology_truth("axis-curve-continuous",X,Y))));
  result=topology_chain(result,proof_diagonal_congruence(op,proof_symm(topology_opened(require_axis_trace(topology_state),X,Y))));
  topology_axis_end(folds,coordinate,extra);return result;
}
static Theorem axis_trace_connected(void){return axis_trace_property(false);}
static Theorem axis_trace_compact(void){return axis_trace_property(true);}
static Theorem axis_curve_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-segment-endpoints"));
  require_topology_theorem(topology_state,jordan_challenge("vertical-segment-endpoints"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-roundtrip"));
  FolFold folds[12],coordinate[8],extra[3];topology_axis_scopes(folds,coordinate,extra);
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),pair=require_complex_pair(topology_state),apply=require_graph_apply(topology_state);
  Symbol rx=unary(re,X),ry=unary(re,Y),ix=unary(im,X),iy=unary(im,Y),c=eq_value(rx,ry),d=eq_value(ix,iy);
  Symbol v=term(require_vertical_segment(topology_state),term(boolean.Pair,ix,iy),rx),h=term(require_horizontal_segment(topology_state),term(boolean.Pair,rx,ry),ix);
  Symbol g=term(require_axis_aligned(topology_state),X,Y),cases=term(boolean.Or,c,unary(boolean.Not,c));
  Theorem alternatives=logic_from_truth(g,boolean_tautology(cases,1,&c)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol guard=term(boolean.And,g,i?unary(boolean.Not,c):c);
    Theorem condition=logic_and_right(logic_assume(guard));
    Theorem selected=bool_implication_transitive(condition,topology_paste_selection(c,v,h,!i));
    selected=topology_equal_chain(topology_exact_under(guard,topology_opened(require_axis_curve(topology_state),X,Y)),selected);
    Theorem coordinateEq=condition;
    if(i) {
      Theorem aligned=logic_rewrite(logic_and_left(logic_assume(guard)),topology_opened(require_axis_aligned(topology_state),X,Y));
      Symbol premise=term(boolean.And,term(boolean.Or,c,d),unary(boolean.Not,c)),atoms[]={c,d};
      Theorem rule=boolean_tautology(term(boolean.Impl,premise,d),2,atoms);
      coordinateEq=logic_apply(logic_from_truth(guard,rule),topology_matched(bool_implications_conjoin(aligned,condition),premise));
    }
    Theorem ends=logic_from_truth(guard,topology_truth(i?"horizontal-segment-endpoints":"vertical-segment-endpoints",term(boolean.Pair,i?rx:ix,i?ry:iy),i?ix:rx));
    Theorem first=topology_equal_chain(topology_guarded_argument(apply,selected,boolean.False,false),logic_and_left(ends));
    first=topology_equal_chain(first,topology_exact_under(guard,complex_equation(topology_state,"cpx-pair-roundtrip",X,X)));
    Theorem last=topology_equal_chain(topology_guarded_argument(apply,selected,boolean.True,false),logic_and_right(ends));
    last=topology_equal_chain(last,topology_guarded_argument(pair,coordinateEq,i?ry:iy,i));
    last=topology_equal_chain(last,topology_exact_under(guard,complex_equation(topology_state,"cpx-pair-roundtrip",Y,Y)));
    branches[i]=bool_implications_conjoin(first,last);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);
  topology_axis_end(folds,coordinate,extra);return result;
}
/* Select a coordinate trace while retaining the ambient hypothesis. */
Theorem topology_axis_trace_selected(Symbol x,Symbol y,bool vertical,Theorem condition) {
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),image=require_curve_image(topology_state);
  Symbol rx=unary(re,x),ry=unary(re,y),ix=unary(im,x),iy=unary(im,y),c=eq_value(rx,ry);
  Symbol v=term(require_vertical_segment(topology_state),term(boolean.Pair,ix,iy),rx),h=term(require_horizontal_segment(topology_state),term(boolean.Pair,rx,ry),ix),g=get_thm(condition)->x;
  Theorem selected=bool_implication_transitive(condition,topology_paste_selection(c,v,h,vertical));
  selected=topology_equal_chain(topology_exact_under(g,topology_opened(require_axis_curve(topology_state),x,y)),selected);
  return topology_equal_chain(topology_exact_under(g,topology_opened(require_axis_trace(topology_state),x,y)),fol_object_congruence(selected,unary(image,context.Bvar0)));
}
static Theorem axis_trace_symmetric(void) {
  require_topology_theorem(topology_state,jordan_challenge("horizontal-segment-reversal"));
  require_topology_theorem(topology_state,jordan_challenge("vertical-segment-reversal"));
  FolFold folds[12],coordinate[8],extra[3],imagefold;topology_axis_scopes(folds,coordinate,extra);
  Symbol re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),image=require_curve_image(topology_state);
  proof_recipes_add_constructor(image);fol_fold_begin(&imagefold,image);
  Symbol rx=unary(re,X),ry=unary(re,Y),ix=unary(im,X),iy=unary(im,Y),c=eq_value(rx,ry),d=eq_value(ix,iy);
  Symbol g=term(require_axis_aligned(topology_state),X,Y),cases=term(boolean.Or,c,unary(boolean.Not,c));
  Theorem alternatives=logic_from_truth(g,boolean_tautology(cases,1,&c)),branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol guard=term(boolean.And,g,i?unary(boolean.Not,c):c);
    Theorem condition=logic_and_right(logic_assume(guard)),coordinateEq=condition;
    if(i){
      Theorem aligned=logic_rewrite(logic_and_left(logic_assume(guard)),topology_opened(require_axis_aligned(topology_state),X,Y));
      Symbol premise=term(boolean.And,term(boolean.Or,c,d),unary(boolean.Not,c)),atoms[]={c,d};
      Theorem rule=boolean_tautology(term(boolean.Impl,premise,d),2,atoms);
      coordinateEq=logic_apply(logic_from_truth(guard,rule),topology_matched(bool_implications_conjoin(aligned,condition),premise));
    }
    Theorem symmetric=eq_symmetric_values(rx,ry);
    if(i)symmetric=proof_diagonal_congruence(boolean.Not,symmetric);
    Theorem reversedCondition=logic_rewrite(condition,symmetric);
    Theorem left=topology_axis_trace_selected(X,Y,!i,condition),right=topology_axis_trace_selected(Y,X,!i,reversedCondition);
    Symbol endpoints=term(boolean.Pair,i?ry:iy,i?rx:ix),op=i?require_horizontal_segment(topology_state):require_vertical_segment(topology_state);
    Theorem swap=logic_from_truth(guard,topology_truth(i?"horizontal-segment-reversal":"vertical-segment-reversal",term(boolean.Pair,i?rx:ix,i?ry:iy),i?ix:rx));
    Theorem fixed=topology_guarded_argument(op,coordinateEq,endpoints,true);
    fixed=fol_object_congruence(fixed,unary(image,context.Bvar0));
    branches[i]=topology_equal_chain(topology_equal_chain(topology_equal_chain(left,swap),fixed),logic_eq_symmetry(right));
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);
  fol_fold_end(&imagefold);topology_axis_end(folds,coordinate,extra);return result;
}
static Theorem axis_trace_endpoints(void) {
  require_topology_theorem(topology_state,jordan_challenge("axis-curve-endpoints"));
  require_topology_theorem(topology_state,jordan_challenge("curve-endpoints"));
  FolFold folds[12],coordinate[8],extra[3];topology_axis_scopes(folds,coordinate,extra);
  Symbol g=term(require_axis_aligned(topology_state),X,Y),curve=term(require_axis_curve(topology_state),X,Y),image=unary(require_curve_image(topology_state),curve);
  Theorem values=topology_implication("axis-curve-endpoints",X,Y,logic_assume(g));
  Theorem members=logic_from_truth(g,topology_truth("curve-endpoints",curve,curve));
  Theorem first=fol_eq_rewrite_bounded(logic_and_left(members),topology_guarded_argument(sets.In,logic_and_left(values),image,false),NULL);
  Theorem last=fol_eq_rewrite_bounded(logic_and_right(members),topology_guarded_argument(sets.In,logic_and_right(values),image,false),NULL);
  Symbol endpoints[]={unary(require_to_cpx(topology_state),X),unary(require_to_cpx(topology_state),Y)};
  Theorem def=proof_symm(topology_opened(require_axis_trace(topology_state),X,Y));
  Theorem firstLaw=proof_congruence(sets.In,proof_refl(endpoints[0]),def),lastLaw=proof_congruence(sets.In,proof_refl(endpoints[1]),def);
  first=logic_rewrite(topology_matched(first,get_thm(firstLaw)->out),firstLaw);
  last=logic_rewrite(topology_matched(last,get_thm(lastLaw)->out),lastLaw);
  Theorem result=bool_implications_conjoin(first,last);topology_axis_end(folds,coordinate,extra);return result;
}
static Theorem axis_trace_joined(void) {
  require_topology_theorem(topology_state,jordan_challenge("axis-curve-endpoints"));
  require_topology_theorem(topology_state,jordan_challenge("axis-curve-continuous"));path_context_prepare();
  FolFold folds[12],coordinate[8],extra[3],pathfold;topology_axis_scopes(folds,coordinate,extra);
  Symbol path=require_path_in(topology_state);proof_recipes_add_constructor(path);fol_fold_begin(&pathfold,path);
  Symbol g=term(require_axis_aligned(topology_state),X,Y),curve=term(require_axis_curve(topology_state),X,Y),image=unary(require_curve_image(topology_state),curve),trace=term(require_axis_trace(topology_state),X,Y);
  Theorem subset=topology_chain(proof_equation(set_subset_reflexive(image)),proof_congruence(sets.Subset,proof_refl(image),proof_symm(topology_opened(require_axis_trace(topology_state),X,Y))));
  Theorem premise=bool_implications_conjoin(logic_from_truth(g,topology_truth("axis-curve-continuous",X,Y)),logic_from_truth(g,subset));
  Theorem def=topology_opened(path,curve,trace);premise=logic_rewrite_reverse(topology_matched(premise,get_thm(def)->f),def);
  Theorem ends=topology_implication("axis-curve-endpoints",X,Y,logic_assume(g));
  Symbol points=term(boolean.Pair,unary(require_to_cpx(topology_state),X),unary(require_to_cpx(topology_state),Y));
  Theorem result=path_join_witness(curve,points,trace,bool_implications_conjoin(premise,ends));
  fol_fold_end(&pathfold);topology_axis_end(folds,coordinate,extra);return result;
}

/* Keep the finite walk and graph representations behind named interfaces. */
static void walk_scopes(FolFold folds[12],FolFold coordinate[8],FolFold axis[3],FolFold extra[6]) {
  topology_axis_scopes(folds,coordinate,axis);
  Symbol ops[]={require_zero_walk(topology_state),require_walk_start(topology_state),require_walk_trace(topology_state),require_rectilinear_walk(topology_state),require_function_graph(topology_state),require_natural_successor(topology_state)};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);if(i==4)fol_fold_binder_begin(extra+i,ops[i],2);else fol_fold_begin(extra+i,ops[i]);}
}
static void walk_end_scopes(FolFold folds[12],FolFold coordinate[8],FolFold axis[3],FolFold extra[6]) {
  for(int i=5;i>=0;--i)fol_fold_end(extra+i);
  topology_axis_end(folds,coordinate,axis);
}
static Theorem walk_nat_zero_normalized(void) {
  Theorem def=topology_opened(require_to_nat(topology_state),boolean.False,boolean.False);
  return topology_chain(def,ite_diagonal(unary(require_natural(topology_state),boolean.False),boolean.False));
}
static Theorem walk_list_law(const char *,Symbol,Symbol,Theorem);
static Theorem zero_walk_start_value(Symbol value) {
  Symbol single=unary(require_list_singleton(topology_state),value),apply=require_graph_apply(topology_state);
  Theorem walkDef=topology_opened(require_zero_walk(topology_state),X,X);
  Theorem def=topology_chain(proof_diagonal_congruence(require_walk_start(topology_state),walkDef),topology_opened(require_walk_start(topology_state),get_thm(walkDef)->f,get_thm(walkDef)->f));
  def=topology_chain(def,fol_equal(get_thm(def)->f,term(apply,single,boolean.False)));
  return topology_chain(def,list_equation(topology_state,"list-singleton-value",value,value));
}
static Theorem zero_walk_trace(void) {
  require_list_theorem(topology_state,list_challenge("list-singleton-value"));
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol value=unary(require_to_cpx(topology_state),X),trace=require_walk_trace(topology_state);
  Theorem walkDef=topology_opened(require_zero_walk(topology_state),X,X);
  /* Substitute the actual pair once; no assumption that all objects are pairs. */
  Theorem opening=topology_chain(proof_diagonal_congruence(trace,walkDef),topology_opened(trace,get_thm(walkDef)->f,get_thm(walkDef)->f));
  ThmBody sum=topology_application(get_thm(opening)->f,sets.Union2),edges=topology_application(sum.y,sets.Iunion);
  Symbol single=unary(require_list_singleton(topology_state),value);
  Theorem index=proof_diagonal_congruence(require_to_nat(topology_state),topology_walk_singleton_count(value));
  index=topology_chain(fol_equal(edges.x,unary(require_to_nat(topology_state),topology_walk_count(single))),index);
  index=topology_chain(index,walk_nat_zero_normalized());
  Theorem empty=proof_congruence(sets.Iunion,index,proof_refl(edges.y));
  empty=topology_chain(empty,set_iunion_empty(edges.y));
  Theorem result=topology_chain(opening,proof_congruence(sets.Union2,proof_refl(sum.x),empty));
  result=topology_chain(result,set_union_empty_right(sum.x));
  Theorem start=zero_walk_start_value(value);
  start=topology_chain(proof_diagonal_congruence(require_walk_start(topology_state),proof_symm(walkDef)),start);
  result=topology_chain(result,proof_diagonal_congruence(sets.Singleton,start));
  walk_end_scopes(folds,coordinate,axis,extra);return eq_introduce(result);
}
static Theorem zero_walk_valid(void) {
  const char *laws[]={"list-singleton-valid","list-singleton-length","list-singleton-image","list-length-valid"};
  for(unsigned i=0;i<4;++i)require_list_theorem(topology_state,list_challenge(laws[i]));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize-valid"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-nonzero"));
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol value=unary(require_to_cpx(topology_state),X),c=require_complex_set(topology_state),single=unary(require_list_singleton(topology_state),value),walk=single,valid=require_rectilinear_walk(topology_state);
  Theorem sv=logic_from_truth(boolean.True,list_truth(topology_state,"list-singleton-valid",value,value));
  Theorem different=topology_chain(eq_proposition(boolean.True,boolean.False),eq_select(boolean.True,boolean.False));
  Theorem nonzero=proof_symm(topology_chain(proof_diagonal_congruence(boolean.Not,different),bool_evaluate(unary(boolean.Not,boolean.False))));
  nonzero=topology_chain(nonzero,proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,proof_symm(list_equation(topology_state,"list-singleton-length",value,value)),proof_refl(boolean.False))));
  Symbol image=set_singleton(value),w=set_subset_witness(image,c),g=term(boolean.And,boolean.True,set_in(w,image));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(g)),set_singleton_membership(w,value));
  Theorem member=topology_chain(complex_truth(topology_state,"cpx-normalize-valid",X,X),proof_symm(complex_equation(topology_state,"cpx-set-membership",value,value)));
  Theorem in=logic_eq_rewrite(logic_from_truth(g,member),topology_guarded_argument(sets.In,logic_eq_symmetry(same),c,false));
  Theorem range=set_subset_intro(image,c,logic_curry(in));
  Theorem imageEq=list_equation(topology_state,"list-singleton-image",value,value);
  range=fol_rewrite_reverse(range,proof_congruence(sets.Subset,imageEq,proof_refl(c)));
  Theorem definition=topology_opened(valid,walk,walk);Symbol nested=get_thm(definition)->f;
  for(unsigned i=0;i<3;++i)nested=topology_application(nested,boolean.And).y;
  Symbol every=nested,k=fol_witness(every,false);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,boolean.True,at.x);
  Theorem count=proof_congruence(sets.In,proof_refl(k),topology_walk_singleton_count(value));
  Theorem falsehood=fol_rewrite(logic_and_right(logic_assume(h)),count);
  falsehood=fol_rewrite(falsehood,set_empty(k));
  Theorem negfalse=logic_from_truth(h,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
  Theorem edges=fol_all_intro(every,logic_curry(logic_contradiction(falsehood,negfalse,at.y)));
  Theorem result=bool_implications_conjoin(sv,bool_implications_conjoin(logic_from_truth(boolean.True,nonzero),bool_implications_conjoin(range,edges)));
  result=topology_chain(logic_close(result),proof_symm(definition));
  result=topology_chain(result,proof_diagonal_congruence(valid,proof_symm(topology_opened(require_zero_walk(topology_state),X,X))));
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem zero_walk_endpoints(void) {
  require_list_theorem(topology_state,list_challenge("list-singleton-value"));
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol value=unary(require_to_cpx(topology_state),X),graph=unary(require_list_singleton(topology_state),value),end=require_walk_end(topology_state),apply=require_graph_apply(topology_state);
  Theorem first=zero_walk_start_value(value),walkDef=topology_opened(require_zero_walk(topology_state),X,X);
  Theorem last=topology_chain(proof_diagonal_congruence(end,walkDef),topology_opened(end,get_thm(walkDef)->f,get_thm(walkDef)->f));
  Theorem index=topology_chain(proof_diagonal_congruence(require_to_nat(topology_state),topology_walk_singleton_count(value)),walk_nat_zero_normalized());
  last=topology_chain(last,proof_congruence(apply,proof_refl(graph),index));
  Theorem start=topology_chain(proof_diagonal_congruence(require_walk_start(topology_state),walkDef),topology_opened(require_walk_start(topology_state),get_thm(walkDef)->f,get_thm(walkDef)->f));
  last=topology_chain(topology_chain(last,proof_symm(start)),first);
  Theorem result=logic_close(bool_implications_conjoin(topology_exact_under(boolean.True,first),topology_exact_under(boolean.True,last)));
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem walk_start_in_trace(void) {
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol start=unary(require_walk_start(topology_state),X);Theorem def=topology_opened(require_walk_trace(topology_state),X,X);ThmBody sum=topology_application(get_thm(def)->f,sets.Union2);
  Theorem self=topology_chain(proof_equation(eq_reflexive(start)),proof_symm(set_singleton_membership(start,start)));
  Theorem member=logic_or_intro(logic_from_truth(boolean.True,self),set_in(start,sum.y),false);
  Theorem law=set_union2_membership(start,sum.x,sum.y);
  member=logic_rewrite_reverse(topology_matched(member,get_thm(law)->f),law);
  Theorem result=topology_chain(logic_close(member),proof_congruence(sets.In,proof_refl(start),proof_symm(def)));
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem walk_in_start(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-start-in-trace"));
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol inside=require_walk_in(topology_state),g=term(inside,X,Y),start=unary(require_walk_start(topology_state),X),trace=unary(require_walk_trace(topology_state),X);
  Theorem subset=logic_and_right(logic_rewrite(logic_assume(g),topology_opened(inside,X,Y)));
  Theorem member=logic_from_truth(g,topology_truth("walk-start-in-trace",X,Y));
  member=fol_align_conclusion_bounded(member,set_in(start,trace),NULL);
  subset=fol_align_conclusion_bounded(subset,set_subset(trace,Y),NULL);
  Theorem result=topology_subset_member(start,trace,Y,subset,member);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem rectilinear_joined_reflexive(void) {
  require_topology_theorem(topology_state,jordan_challenge("zero-walk-valid"));
  require_topology_theorem(topology_state,jordan_challenge("zero-walk-trace"));
  require_topology_theorem(topology_state,jordan_challenge("zero-walk-endpoints"));path_context_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6],joinedfold,insidefold,endfold;walk_scopes(folds,coordinate,axis,extra);
  Symbol joined=require_rectilinear_joined(topology_state),inside=require_walk_in(topology_state),end=require_walk_end(topology_state);
  proof_recipes_add_constructor(joined);fol_fold_begin(&joinedfold,joined);proof_recipes_add_constructor(inside);fol_fold_begin(&insidefold,inside);proof_recipes_add_constructor(end);fol_fold_begin(&endfold,end);
  Symbol value=unary(require_to_cpx(topology_state),X),walk=unary(require_zero_walk(topology_state),X),single=set_singleton(value),g=set_in(value,Y),trace=unary(require_walk_trace(topology_state),walk);
  Symbol w=set_subset_witness(single,Y),h=term(boolean.And,g,set_in(w,single));
  Theorem same=logic_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(w,value));
  Theorem member=logic_eq_rewrite(logic_and_left(logic_assume(h)),topology_guarded_argument(sets.In,logic_eq_symmetry(same),Y,false));
  Theorem subset=set_subset_intro(single,Y,logic_curry(member));
  Theorem shape=topology_exact_truth(topology_truth("zero-walk-trace",X,Y));
  Theorem transport=proof_congruence(sets.Subset,proof_symm(shape),proof_refl(Y));
  subset=logic_rewrite(topology_matched(subset,get_thm(transport)->out),transport);
  subset=topology_matched(subset,set_subset(trace,Y));
  Theorem valid=logic_from_truth(g,topology_truth("zero-walk-valid",X,Y));
  Theorem def=topology_opened(inside,walk,Y),in=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(valid,subset),get_thm(def)->f),def);
  Theorem ends=logic_from_truth(g,topology_truth("zero-walk-endpoints",X,Y));
  def=topology_opened(joined,term(boolean.Pair,value,value),Y);
  Theorem result=fol_exists_intro(get_thm(def)->f,walk,bool_implications_conjoin(in,ends));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  fol_fold_end(&endfold);fol_fold_end(&insidefold);fol_fold_end(&joinedfold);walk_end_scopes(folds,coordinate,axis,extra);return result;
}

/* Elementary index facts for the two-vertex graph. */
Theorem topology_walk_set_truth(const char *name,Symbol a,Symbol b) {
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem t=proof_equation(proof_instantiate(require_set_theory_theorem(topology_state,c),a,b));
  return topology_chain(t,topology_opened(require_set_theory_challenge(topology_state,c),a,b));
}
static Theorem walk_natural_one(void) {
  Theorem zero=topology_walk_set_truth("nat-zero",X,Y),next=topology_walk_set_truth("nat-successor",boolean.False,boolean.False);
  Theorem result=logic_close(logic_apply(logic_from_truth(boolean.True,next),logic_from_truth(boolean.True,zero)));
  return topology_chain(result,proof_diagonal_congruence(require_natural(topology_state),arithmetic_successor_zero(topology_state)));
}
/* An edge is a singleton vertex list followed by one snoc. Its geometry
 * follows from the reusable list-walk constructor laws. */
static Theorem edge_walk_endpoints(void) {
  const char *deps[]={"zero-walk-valid","zero-walk-endpoints","append-walk-start","append-walk-end"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  Symbol w=unary(require_zero_walk(topology_state),X);
  Theorem valid=logic_from_truth(boolean.True,topology_truth("zero-walk-valid",X,X));
  Theorem start=topology_implication("append-walk-start",w,Y,valid);
  Theorem zero=logic_from_truth(boolean.True,topology_truth("zero-walk-endpoints",X,X));
  start=topology_equal_chain(start,logic_and_left(zero));
  Theorem end=topology_implication("append-walk-end",w,Y,valid);
  Theorem def=topology_opened(require_edge_walk(topology_state),X,Y);
  start=topology_equal_chain(topology_exact_under(boolean.True,proof_diagonal_congruence(require_walk_start(topology_state),def)),start);
  end=topology_equal_chain(topology_exact_under(boolean.True,proof_diagonal_congruence(require_walk_end(topology_state),def)),end);
  return logic_close(bool_implications_conjoin(start,end));
}
static Theorem edge_walk_valid(void) {
  const char *deps[]={"zero-walk-valid","zero-walk-endpoints","append-walk-valid"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  Symbol aligned=require_axis_aligned(topology_state),w=unary(require_zero_walk(topology_state),X),a=unary(require_to_cpx(topology_state),X),g=term(aligned,X,Y);
  Theorem coords[2];
  for(unsigned i=0;i<2;++i)coords[i]=proof_congruence(equality_axioms.Eq,complex_projection_normalized(topology_state,i,X),proof_refl(unary(i?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),Y)));
  Theorem normalization=topology_chain(topology_opened(aligned,a,Y),proof_congruence(boolean.Or,coords[0],coords[1]));
  normalization=topology_chain(normalization,proof_symm(topology_opened(aligned,X,Y)));
  Theorem edge=fol_rewrite_reverse(logic_assume(g),normalization);
  Theorem end=logic_and_right(logic_from_truth(g,topology_truth("zero-walk-endpoints",X,X)));
  edge=fol_eq_rewrite_bounded(edge,topology_guarded_argument(aligned,logic_eq_symmetry(end),Y,false),NULL);
  Theorem valid=logic_from_truth(g,topology_truth("zero-walk-valid",X,X));
  Theorem result=topology_implication("append-walk-valid",w,Y,bool_implications_conjoin(valid,edge));
  return fol_rewrite_reverse(result,proof_diagonal_congruence(require_rectilinear_walk(topology_state),topology_opened(require_edge_walk(topology_state),X,Y)));
}
/* The edge geometry only sees the normalized complex coordinates. */
static Theorem axis_trace_normalized(void) {
  Symbol a=unary(require_to_cpx(topology_state),X),b=unary(require_to_cpx(topology_state),Y),axis=require_axis_curve(topology_state),trace=require_axis_trace(topology_state);
  Theorem re[2]={complex_projection_normalized(topology_state,false,X),complex_projection_normalized(topology_state,false,Y)},im[2]={complex_projection_normalized(topology_state,true,X),complex_projection_normalized(topology_state,true,Y)};
  Theorem vertical=proof_congruence(require_vertical_segment(topology_state),proof_congruence(boolean.Pair,im[0],im[1]),re[0]);
  Theorem horizontal=proof_congruence(require_horizontal_segment(topology_state),proof_congruence(boolean.Pair,re[0],re[1]),im[0]);
  Theorem curve=topology_chain(topology_chain(topology_opened(axis,a,b),ite_rewrite(proof_congruence(equality_axioms.Eq,re[0],re[1]),vertical,horizontal)),proof_symm(topology_opened(axis,X,Y)));
  return topology_chain(topology_chain(topology_opened(trace,a,b),proof_diagonal_congruence(require_curve_image(topology_state),curve)),proof_symm(topology_opened(trace,X,Y)));
}
static Theorem edge_walk_trace(void) {
  const char *deps[]={"zero-walk-valid","zero-walk-endpoints","zero-walk-trace","append-walk-trace","axis-trace-endpoints"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  Symbol trace=require_walk_trace(topology_state),ax=require_axis_trace(topology_state),w=unary(require_zero_walk(topology_state),X);
  Symbol a=unary(require_to_cpx(topology_state),X),b=unary(require_to_cpx(topology_state),Y),image=term(ax,X,Y),g=term(require_axis_aligned(topology_state),X,Y);
  Theorem valid=logic_from_truth(g,topology_truth("zero-walk-valid",X,X));
  Theorem result=topology_implication("append-walk-trace",w,Y,valid);
  result=topology_equal_chain(topology_exact_under(g,proof_diagonal_congruence(trace,topology_opened(require_edge_walk(topology_state),X,Y))),result);
  Theorem zero=logic_from_truth(g,topology_truth("zero-walk-trace",X,X));
  Theorem end=logic_and_right(logic_from_truth(g,topology_truth("zero-walk-endpoints",X,X)));
  Theorem segment=topology_equal_chain(topology_guarded_argument(ax,end,b,false),topology_exact_under(g,axis_trace_normalized()));
  Theorem shape=topology_equal_chain(topology_guarded_argument(sets.Union2,zero,term(ax,unary(require_walk_end(topology_state),w),b),false),topology_guarded_argument(sets.Union2,segment,set_singleton(a),true));
  result=topology_equal_chain(result,shape);
  Theorem member=logic_and_left(topology_implication("axis-trace-endpoints",X,Y,logic_assume(g)));
  Theorem absorb=bool_implication_transitive(topology_matched(member,set_in(a,image)),set_insert_absorb(image,a));
  return topology_equal_chain(topology_equal_chain(result,topology_exact_under(g,set_lattice_commutative(true,set_singleton(a),image))),absorb);
}
static Theorem rectilinear_joined_edge(void) {
  const char *deps[]={"edge-walk-valid","edge-walk-endpoints","edge-walk-trace"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));path_context_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6],more[4];walk_scopes(folds,coordinate,axis,extra);
  Symbol op=require_edge_walk(topology_state),inside=require_walk_in(topology_state),joined=require_rectilinear_joined(topology_state),end=require_walk_end(topology_state),ops[]={op,inside,joined,end};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol walk=term(op,X,Y),image=term(require_axis_trace(topology_state),X,Y),g=term(require_axis_aligned(topology_state),X,Y),trace=unary(require_walk_trace(topology_state),walk);
  Theorem equality=topology_implication("edge-walk-trace",X,Y,logic_assume(g));
  Theorem subset=logic_eq_rewrite(logic_from_truth(g,proof_equation(set_subset_reflexive(image))),topology_guarded_argument(sets.Subset,logic_eq_symmetry(equality),image,false));
  subset=topology_matched(subset,set_subset(trace,image));
  Theorem valid=topology_implication("edge-walk-valid",X,Y,logic_assume(g));
  Theorem def=topology_opened(inside,walk,image),in=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(valid,subset),get_thm(def)->f),def);
  Theorem endpoints=logic_from_truth(g,topology_truth("edge-walk-endpoints",X,Y));
  Symbol points=term(boolean.Pair,unary(require_to_cpx(topology_state),X),unary(require_to_cpx(topology_state),Y));
  def=topology_opened(joined,points,image);
  Theorem result=fol_exists_intro(get_thm(def)->f,walk,bool_implications_conjoin(in,endpoints));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem walk_subset(void) {
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol inside=require_walk_in(topology_state),trace=unary(require_walk_trace(topology_state),X),a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=term(boolean.And,term(inside,X,a),set_subset(a,b));
  Theorem parts=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(inside,X,a));
  Theorem subset=topology_subset_chain(trace,a,b,logic_and_right(parts),logic_and_right(logic_assume(g)));
  Theorem def=topology_opened(inside,X,b),result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_and_left(parts),subset),get_thm(def)->f),def);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem rectilinear_joined_subset(void) {
  require_topology_theorem(topology_state,jordan_challenge("walk-subset"));path_context_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6],more[3];walk_scopes(folds,coordinate,axis,extra);
  Symbol inside=require_walk_in(topology_state),joined=require_rectilinear_joined(topology_state),ops[]={inside,joined,require_walk_end(topology_state)};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),g=term(boolean.And,term(joined,X,a),set_subset(a,b));
  Theorem ex=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(joined,X,a));
  Symbol walk=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex);
  Theorem in=topology_implication("walk-subset",walk,Y,bool_implications_conjoin(logic_and_left(parts),logic_and_right(logic_assume(g))));
  Theorem def=topology_opened(joined,X,b),result=fol_exists_intro(get_thm(def)->f,walk,bool_implications_conjoin(in,logic_and_right(parts)));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);
  for(int i=2;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
Theorem topology_walk_set_apply(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem law=topology_walk_set_truth(name,a,b);ThmBody d=topology_application(get_thm(law)->f,boolean.Impl);
  return bool_implication_transitive(topology_matched(premise,d.x),proof_as_application(law,boolean.Impl,d.x,d.y));
}
static Theorem append_projection(Symbol walk,Symbol point) {
  Theorem result=topology_opened(require_append_walk(topology_state),walk,point);
  Symbol graph=term(require_list_snoc(topology_state),walk,unary(require_to_cpx(topology_state),point));
  return topology_chain(result,fol_equal(get_thm(result)->f,graph));
}
Theorem topology_walk_append_count(Symbol w,Symbol point,Theorem valid) {
  FolFold raw;fol_unfold_begin(&raw,require_append_walk(topology_state));
  Symbol g=get_thm(valid)->x,value=unary(require_to_cpx(topology_state),point);
  Theorem result=topology_equal_chain(topology_exact_under(g,proof_diagonal_congruence(require_walk_count(topology_state),append_projection(w,point))),topology_walk_snoc_count(w,value,valid));
  fol_fold_end(&raw);return result;
}
static Theorem walk_finish(const char *name,Theorem result) {
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  Theorem target=topology_opened(challenge,X,Y),raw=proof_equation(result);
  return topology_chain(raw,fol_equal(get_thm(raw)->f,get_thm(target)->f));
}
/* Constructors use the list operations directly. */
static Theorem walk_list_law(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem t=list_truth(topology_state,name,a,b);
  ThmBody h=topology_application(get_thm(t)->f,boolean.Impl);
  return bool_implication_transitive(topology_matched(premise,h.x),proof_as_application(t,boolean.Impl,h.x,h.y));
}
static void walk_list_prepare(void) {
  const char *names[]={"list-length-valid","list-snoc-valid","list-snoc-length","list-snoc-old-value","list-snoc-last"};
  for(size_t i=0;i<sizeof(names)/sizeof(*names);++i)require_list_theorem(topology_state,list_challenge(names[i]));
}

static Theorem append_walk_function(void) {
  walk_list_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol g=unary(require_rectilinear_walk(topology_state),X),old=X,value=unary(require_to_cpx(topology_state),Y),snoc=term(require_list_snoc(topology_state),old,value);
  Theorem result=list_function(topology_state,snoc,logic_from_truth(g,list_truth(topology_state,"list-snoc-valid",old,value)));
  result=fol_eq_rewrite_bounded(result,topology_guarded_argument(require_function(topology_state),logic_eq_symmetry(topology_exact_under(g,append_projection(X,Y))),Y,false),NULL);
  result=walk_finish("append-walk-function",result);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem append_walk_old_value(void) {
  walk_list_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol point=unary(boolean.P0,Y),k=unary(boolean.P1,Y),old=X,index=unary(require_natural_successor(topology_state),topology_walk_count(X)),value=unary(require_to_cpx(topology_state),point),apply=require_graph_apply(topology_state);
  Symbol g=term(boolean.And,unary(require_rectilinear_walk(topology_state),X),set_in(k,index));Theorem valid=logic_and_left(logic_assume(g)),islist=topology_walk_vertex_list(X,valid);
  Theorem parts=fol_rewrite(valid,topology_walk_structure(X)),domain=logic_and_left(logic_and_right(logic_and_right(parts)));
  Theorem length=topology_equal_chain(walk_list_law("list-length-valid",old,Y,islist),domain);
  Theorem member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),topology_guarded_argument(sets.In,logic_eq_symmetry(length),k,true),NULL);
  Theorem result=walk_list_law("list-snoc-old-value",old,term(boolean.Pair,value,k),member);
  result=topology_equal_chain(topology_guarded_argument(apply,topology_exact_under(get_thm(valid)->x,append_projection(X,point)),k,false),result);
  result=topology_equal_chain(result,topology_guarded_argument(apply,walk_list_law("to-list-identity",old,Y,islist),k,false));
  result=walk_finish("append-walk-old-value",result);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
Theorem topology_walk_natural_next(Symbol n) {
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-closed");Theorem t=proof_equation(proof_instantiate(require_arithmetic_theorem(topology_state,c),n,n));
  t=topology_chain(t,topology_opened(definition_require(topology_state,&c->recipe),n,n));
  Symbol v=unary(require_to_nat(topology_state),n);t=logic_close(topology_walk_set_apply("nat-successor",v,v,logic_from_truth(boolean.True,t)));
  return topology_chain(t,proof_diagonal_congruence(require_natural(topology_state),proof_symm(topology_opened(require_natural_successor(topology_state),n,n))));
}
static Theorem append_walk_end(void) {
  walk_list_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol g=unary(require_rectilinear_walk(topology_state),X),old=X,n=topology_walk_count(X),index=unary(require_natural_successor(topology_state),n),value=unary(require_to_cpx(topology_state),Y),apply=require_graph_apply(topology_state),snoc=term(require_list_snoc(topology_state),old,value);
  Theorem valid=logic_assume(g),parts=fol_rewrite(valid,topology_walk_structure(X)),domain=logic_and_left(logic_and_right(logic_and_right(parts))),islist=topology_walk_vertex_list(X,valid);
  Theorem length=topology_equal_chain(walk_list_law("list-length-valid",old,Y,islist),domain);
  Theorem count=topology_walk_append_count(X,Y,valid);
  Theorem normalize=topology_equal_chain(topology_guarded_argument(require_to_nat(topology_state),count,Y,false),topology_walk_fixed_natural(index,logic_from_truth(g,topology_walk_natural_next(n))));
  Theorem result=topology_exact_under(g,topology_opened(require_walk_end(topology_state),term(require_append_walk(topology_state),X,Y),term(require_append_walk(topology_state),X,Y)));
  result=topology_equal_chain(result,topology_guarded_argument(apply,normalize,term(require_append_walk(topology_state),X,Y),true));
  result=topology_equal_chain(result,topology_guarded_argument(apply,topology_exact_under(get_thm(valid)->x,append_projection(X,Y)),index,false));
  result=topology_equal_chain(result,topology_guarded_argument(apply,logic_eq_symmetry(length),snoc,true));
  result=topology_equal_chain(result,topology_exact_under(g,list_equation(topology_state,"list-snoc-last",old,value)));
  result=walk_finish("append-walk-end",result);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
Theorem topology_walk_fixed_natural(Symbol n,Theorem natural) {
  Symbol g=get_thm(natural)->x,to=require_to_nat(topology_state);
  Symbol premise=unary(require_natural(topology_state),n);
  Theorem selected=bool_implication_transitive(topology_matched(natural,premise),topology_paste_selection(premise,n,boolean.False,true));
  return topology_equal_chain(topology_exact_under(g,topology_opened(to,n,n)),selected);
}
Theorem topology_walk_next_as_successor(Symbol n,Theorem natural) {
  Symbol g=get_thm(natural)->x,succ=require_successor(topology_state);
  return topology_equal_chain(topology_exact_under(g,topology_opened(require_natural_successor(topology_state),n,n)),fol_object_congruence(topology_walk_fixed_natural(n,natural),unary(succ,context.Bvar0)));
}
static Theorem append_walk_domain(void) {
  walk_list_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol g=unary(require_rectilinear_walk(topology_state),X),old=X,value=unary(require_to_cpx(topology_state),Y),snoc=term(require_list_snoc(topology_state),old,value),next=require_natural_successor(topology_state);
  Theorem valid=logic_assume(g),parts=fol_rewrite(valid,topology_walk_structure(X)),domain=logic_and_left(logic_and_right(logic_and_right(parts))),islist=topology_walk_vertex_list(X,valid);
  Theorem length=topology_equal_chain(walk_list_law("list-length-valid",old,Y,islist),domain);
  Theorem sv=logic_from_truth(g,list_truth(topology_state,"list-snoc-valid",old,value));
  Theorem result=topology_guarded_argument(require_function_domain(topology_state),topology_exact_under(get_thm(valid)->x,append_projection(X,Y)),Y,false);
  result=topology_equal_chain(result,logic_eq_symmetry(walk_list_law("list-length-valid",snoc,Y,sv)));
  result=topology_equal_chain(result,topology_exact_under(g,list_equation(topology_state,"list-snoc-length",old,value)));
  result=topology_equal_chain(result,topology_guarded_argument(next,length,Y,false));
  Theorem count=topology_walk_append_count(X,Y,valid);
  result=topology_equal_chain(result,topology_guarded_argument(next,logic_eq_symmetry(count),Y,false));
  result=walk_finish("append-walk-domain",result);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem append_walk_range(void) {
  require_topology_theorem(topology_state,jordan_challenge("append-walk-vertex-image"));
  require_complex_theorem(topology_state,complex_challenge("cpx-normalize-valid"));
  require_complex_theorem(topology_state,complex_challenge("cpx-set-membership"));
  FolFold folds[12],coordinate[8],axis[3],extra[6];walk_scopes(folds,coordinate,axis,extra);
  Symbol g=unary(require_rectilinear_walk(topology_state),X),value=unary(require_to_cpx(topology_state),Y),c=require_complex_set(topology_state),old=fun_image(X),single=set_singleton(value);
  Theorem valid=logic_assume(g),parts=fol_rewrite(valid,topology_walk_structure(X));
  Theorem range=logic_and_left(logic_and_right(logic_and_right(logic_and_right(parts))));
  Symbol z=set_subset_witness(single,c),h=term(boolean.And,g,set_in(z,single));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(h)),set_singleton_membership(z,value));
  Theorem good=topology_chain(complex_truth(topology_state,"cpx-normalize-valid",Y,Y),proof_symm(complex_equation(topology_state,"cpx-set-membership",value,value)));
  Theorem member=fol_eq_rewrite_bounded(logic_from_truth(h,good),topology_guarded_argument(sets.In,logic_eq_symmetry(same),c,false),NULL);
  Theorem sub=set_subset_intro(single,c,logic_curry(member));
  Theorem result=bool_implication_transitive(topology_matched(bool_implications_conjoin(range,sub),get_thm(set_union_subset(old,single,c))->x),set_union_subset(old,single,c));
  Theorem image=topology_implication("append-walk-vertex-image",X,Y,valid);
  result=fol_eq_rewrite_bounded(result,topology_guarded_argument(sets.Subset,logic_eq_symmetry(image),c,false),NULL);
  result=walk_finish("append-walk-range",result);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}

/* Initial segments and their successor endpoints are handled as ordinals;
   no conversion to integer arithmetic is needed for walk indices. */
Theorem topology_walk_successor_member(Symbol n,Symbol k,Theorem natural,Theorem either) {
  Theorem shape=topology_exact_truth(topology_walk_set_truth("successor-membership",n,k));
  Theorem result=logic_rewrite_reverse(topology_matched(either,get_thm(shape)->f),shape);
  Theorem transport=topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_next_as_successor(n,natural)),k,true);
  return logic_eq_rewrite(topology_matched(result,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
}
/* k<n implies next(k)<next(n), directly in the ordinal representation. */
Theorem topology_walk_next_member(Symbol n,Symbol k,Theorem natn,Theorem member) {
  Theorem natk=topology_walk_set_apply("nat-member",n,k,bool_implications_conjoin(natn,member));
  Theorem ordk=logic_and_left(fol_rewrite(natk,topology_opened(require_natural(topology_state),k,k))),ordn=logic_and_left(fol_rewrite(natn,topology_opened(require_natural(topology_state),n,n)));
  Theorem comparison=topology_walk_set_apply("ordinal-successor-comparison",k,n,bool_implications_conjoin(ordk,ordn));
  Theorem result=logic_eq_rewrite(member,logic_eq_symmetry(comparison));
  Theorem normalized=topology_equal_chain(topology_guarded_argument(sets.In,topology_walk_next_as_successor(k,natk),unary(require_natural_successor(topology_state),n),false),topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,natn),unary(require_successor(topology_state),k),true));
  Theorem reverse=logic_eq_symmetry(normalized);
  return logic_eq_rewrite(topology_matched(result,topology_application(get_thm(reverse)->y,equality_axioms.Eq).x),reverse);
}
static Theorem append_walk_valid(void) {
  const char *deps[]={"append-walk-function","append-walk-domain","append-walk-range","append-walk-old-value","append-walk-end"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setdeps[]={"successor-membership","nat-member","ordinal-successor-comparison"};
  for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setdeps[i]));
  Symbol n=topology_walk_count(X);Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[12],coordinate[8],axis[3],extra[6],appendfold;walk_scopes(folds,coordinate,axis,extra);
  Symbol op=require_append_walk(topology_state),valid=require_rectilinear_walk(topology_state),aligned=require_axis_aligned(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state);
  proof_recipes_add_constructor(op);fol_fold_begin(&appendfold,op);
  Symbol walk=term(op,X,Y),old=(X),graph=(walk),m=unary(next,n),end=unary(require_walk_end(topology_state),X),value=unary(require_to_cpx(topology_state),Y);
  Symbol g=term(boolean.And,unary(valid,X),term(aligned,end,Y));
  Theorem assumption=logic_and_left(logic_assume(g)),parts=fol_rewrite(assumption,topology_walk_structure(X)),natural=logic_and_left(parts);
  Theorem oldEdges=parts;for(unsigned i=0;i<4;++i)oldEdges=logic_and_right(oldEdges);
  Theorem target=topology_walk_structure(walk);Symbol every=get_thm(target)->f;for(unsigned i=0;i<4;++i)every=topology_application(every,boolean.And).y;
  Symbol k=fol_witness(every,false),kn=unary(next,k);ThmBody at=topology_application(get_thm(fol_evaluate(k,fol_body(every,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,g,at.x);
  Theorem count=topology_walk_append_count(X,Y,assumption);
  Theorem bound=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),topology_guarded_argument(sets.In,logic_weaken(h,count),k,true),NULL);
  Theorem nk=logic_eq_rewrite(topology_matched(bound,set_in(k,m)),topology_guarded_argument(sets.In,topology_walk_next_as_successor(n,logic_weaken(h,natural)),k,true));
  Theorem splitShape=topology_exact_truth(topology_walk_set_truth("successor-membership",n,k));
  Theorem split=logic_rewrite(topology_matched(nk,get_thm(splitShape)->out),splitShape);
  Symbol branches[]={set_in(k,n),eq_value(k,n)};Theorem edges[2];
  for(unsigned i=0;i<2;++i) {
    Symbol b=term(boolean.And,h,branches[i]);Theorem chosen=logic_and_right(logic_assume(b)),natn=logic_weaken(b,natural),a=logic_weaken(b,assumption);
    Theorem first,last,alignment;
    if(!i) {
      Theorem member=topology_walk_successor_member(n,k,natn,logic_or_intro(chosen,eq_value(k,n),false));
      first=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,k),bool_implications_conjoin(a,member));
      member=topology_walk_next_member(n,k,natn,chosen);
      last=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,kn),bool_implications_conjoin(a,member));
      alignment=logic_apply(fol_all_eliminate(logic_weaken(b,oldEdges),k),chosen);
    } else {
      Theorem nn=topology_walk_successor_member(n,n,natn,logic_or_intro(logic_from_truth(b,proof_equation(eq_reflexive(n))),set_in(n,n),true));
      first=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,n),bool_implications_conjoin(a,nn));
      first=topology_equal_chain(topology_guarded_argument(apply,chosen,graph,true),first);
      Theorem oldEnd=topology_equal_chain(topology_exact_under(b,topology_opened(require_walk_end(topology_state),X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natn),old,true));
      first=topology_equal_chain(first,logic_eq_symmetry(oldEnd));
      Theorem newEnd=topology_opened(require_walk_end(topology_state),walk,walk);
      Theorem normalize=topology_equal_chain(topology_guarded_argument(require_to_nat(topology_state),logic_weaken(b,count),Y,false),topology_walk_fixed_natural(m,logic_from_truth(b,nextNatural)));
      Theorem endValue=topology_equal_chain(topology_exact_under(b,newEnd),topology_guarded_argument(apply,normalize,graph,true));
      last=topology_equal_chain(topology_guarded_argument(apply,fol_object_congruence(chosen,unary(next,context.Bvar0)),graph,true),logic_eq_symmetry(endValue));
      last=topology_equal_chain(last,topology_implication("append-walk-end",X,Y,a));
      Theorem coords[2];for(unsigned j=0;j<2;++j)coords[j]=proof_congruence(equality_axioms.Eq,proof_refl(unary(j?require_complex_imag_part(topology_state):require_complex_real_part(topology_state),end)),complex_projection_normalized(topology_state,j,Y));
      Theorem normalized=topology_chain(topology_chain(topology_opened(aligned,end,value),proof_congruence(boolean.Or,coords[0],coords[1])),proof_symm(topology_opened(aligned,end,Y)));
      alignment=logic_rewrite_reverse(logic_weaken(b,logic_and_right(logic_assume(g))),normalized);
    }
    Symbol left=topology_application(get_thm(first)->y,equality_axioms.Eq).y,right=term(apply,graph,kn);
    Theorem transport=topology_equal_chain(topology_guarded_argument(aligned,first,right,false),topology_guarded_argument(aligned,last,left,true));
    edges[i]=topology_matched(logic_eq_rewrite(alignment,logic_eq_symmetry(transport)),at.y);
  }
  Theorem all=fol_all_intro(every,logic_curry(logic_or_cases(split,edges[0],edges[1])));
  Theorem function=topology_implication("append-walk-function",X,Y,assumption),domain=topology_implication("append-walk-domain",X,Y,assumption),range=topology_implication("append-walk-range",X,Y,assumption);
  Theorem newNatural=fol_eq_rewrite_bounded(logic_from_truth(g,nextNatural),topology_guarded_argument(require_natural(topology_state),logic_eq_symmetry(count),Y,false),NULL);
  Theorem result=bool_implications_conjoin(newNatural,bool_implications_conjoin(function,bool_implications_conjoin(domain,bool_implications_conjoin(range,all))));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(target)->f),target);result=walk_finish("append-walk-valid",result);
  fol_fold_end(&appendfold);walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem append_walk_start(void) {
  require_topology_theorem(topology_state,jordan_challenge("append-walk-old-value"));
  require_set_theory_theorem(topology_state,set_theory_challenge("successor-nonzero"));require_set_theory_theorem(topology_state,set_theory_challenge("ordinal-zero-order"));
  Symbol n=topology_walk_count(X),m=unary(require_natural_successor(topology_state),n);Theorem natural=topology_walk_natural_next(n);
  FolFold folds[12],coordinate[8],axis[3],extra[6],appendfold;walk_scopes(folds,coordinate,axis,extra);
  Symbol op=require_append_walk(topology_state),g=unary(require_rectilinear_walk(topology_state),X);proof_recipes_add_constructor(op);fol_fold_begin(&appendfold,op);
  Theorem ordinal=logic_and_left(logic_rewrite(logic_from_truth(g,natural),topology_opened(require_natural(topology_state),m,m)));
  Theorem nonzero=topology_walk_set_truth("successor-nonzero",unary(require_to_nat(topology_state),n),X);
  Theorem shape=proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,proof_symm(topology_opened(require_natural_successor(topology_state),n,n)),proof_refl(boolean.False)));
  nonzero=topology_chain(nonzero,shape);
  Theorem order=topology_walk_set_apply("ordinal-zero-order",m,m,ordinal),reverse=logic_eq_symmetry(order);
  Theorem member=logic_eq_rewrite(topology_matched(logic_from_truth(g,nonzero),topology_application(get_thm(reverse)->y,equality_axioms.Eq).x),reverse);
  Theorem result=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,boolean.False),bool_implications_conjoin(logic_assume(g),member));
  Symbol start=require_walk_start(topology_state),walk=term(op,X,Y);
  result=topology_equal_chain(topology_exact_under(g,topology_opened(start,walk,walk)),result);
  result=topology_equal_chain(result,topology_exact_under(g,proof_symm(topology_opened(start,X,X))));
  result=walk_finish("append-walk-start",result);
  fol_fold_end(&appendfold);walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem append_walk_trace(void) {
  const char *deps[]={"append-walk-start","append-walk-old-value","append-walk-end"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setsdeps[]={"successor-membership","nat-member","ordinal-successor-comparison"};for(unsigned i=0;i<3;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setsdeps[i]));
  (void)set_iunion_insert(X,Y,X);(void)set_iunion_congruence(X,Y,X);
  Symbol n=topology_walk_count(X),m=unary(require_natural_successor(topology_state),n);Theorem nextNatural=topology_walk_natural_next(n);
  FolFold folds[12],coordinate[8],axis[3],extra[6],appendfold,listfold;walk_scopes(folds,coordinate,axis,extra);
  Symbol op=require_append_walk(topology_state),trace=require_walk_trace(topology_state),ax=require_axis_trace(topology_state),apply=require_graph_apply(topology_state),next=require_natural_successor(topology_state),end=require_walk_end(topology_state);
  proof_recipes_add_constructor(op);fol_fold_begin(&appendfold,op);
  proof_recipes_add_constructor(require_list_snoc(topology_state));fol_fold_begin(&listfold,require_list_snoc(topology_state));
  Symbol walk=term(op,X,Y),graph=(walk),old=(X),g=unary(require_rectilinear_walk(topology_state),X),v=unary(require_to_cpx(topology_state),Y);
  Theorem parts=fol_rewrite(logic_assume(g),topology_walk_structure(X)),natural=logic_and_left(parts);
  Theorem oldOpen=topology_opened(trace,X,X),newOpen=topology_opened(trace,walk,walk);
  ThmBody oldSum=topology_application(get_thm(oldOpen)->f,sets.Union2),newSum=topology_application(get_thm(newOpen)->f,sets.Union2);
  ThmBody oldEdges=topology_application(oldSum.y,sets.Iunion),newEdges=topology_application(newSum.y,sets.Iunion);
  proof_profile_enter("walk trace: new domain");
  Theorem count=topology_walk_append_count(X,Y,logic_assume(g));
  Theorem domain=topology_equal_chain(topology_guarded_argument(require_to_nat(topology_state),count,Y,false),topology_walk_fixed_natural(m,logic_from_truth(g,nextNatural)));
  domain=topology_equal_chain(domain,topology_walk_next_as_successor(n,natural));
  domain=topology_equal_chain(domain,topology_exact_under(g,topology_opened(require_successor(topology_state),n,n)));
  Theorem enlarged=fol_object_congruence(domain,set_iunion(context.Bvar0,ctx_comp(newEdges.y,ctx_keep(context.Tail))));
  enlarged=topology_equal_chain(enlarged,topology_exact_under(g,set_iunion_insert(n,newEdges.y,n)));
  proof_profile_leave();
  proof_profile_enter("walk trace: old edges");
  /* Restrict old edges before transporting the binder, so values beyond the
     old vertex domain are never constrained. */
  Theorem congruence=set_iunion_congruence(n,newEdges.y,oldEdges.y);Symbol every=get_thm(congruence)->x;
  Symbol k=fol_witness(every,false),h=term(boolean.And,g,set_in(k,n)),kn=unary(next,k);
  Theorem member=logic_and_right(logic_assume(h)),natn=logic_weaken(h,natural),a=logic_weaken(h,logic_assume(g));
  Theorem firstMember=topology_walk_successor_member(n,k,natn,logic_or_intro(member,eq_value(k,n),false));
  Theorem first=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,k),bool_implications_conjoin(a,firstMember));
  Theorem last=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,kn),bool_implications_conjoin(a,topology_walk_next_member(n,k,natn,member)));
  Theorem same=topology_equal_chain(topology_guarded_argument(ax,first,term(apply,graph,kn),false),topology_guarded_argument(ax,last,term(apply,old,k),true));
  Theorem all=fol_all_intro(every,logic_curry(same));
  Theorem initialEdges=bool_implication_transitive(all,congruence);
  Theorem fixedCount=topology_exact_truth(logic_close(topology_walk_fixed_natural(n,logic_from_truth(boolean.True,topology_walk_count_natural(X)))));
  initialEdges=topology_equal_chain(initialEdges,topology_exact_under(g,proof_congruence(sets.Iunion,proof_symm(fixedCount),proof_refl(oldEdges.y))));
  proof_profile_leave();
  proof_profile_enter("walk trace: final edge");
  /* The newly indexed edge has the old endpoint and the appended endpoint. */
  Theorem nn=topology_walk_successor_member(n,n,natural,logic_or_intro(logic_from_truth(g,proof_equation(eq_reflexive(n))),set_in(n,n),true));
  first=topology_implication("append-walk-old-value",X,term(boolean.Pair,Y,n),bool_implications_conjoin(logic_assume(g),nn));
  Theorem oldEnd=topology_equal_chain(topology_exact_under(g,topology_opened(end,X,X)),topology_guarded_argument(apply,topology_walk_fixed_natural(n,natural),old,true));
  first=topology_equal_chain(first,logic_eq_symmetry(oldEnd));
  Theorem newEnd=topology_equal_chain(topology_exact_under(g,topology_opened(end,walk,walk)),topology_guarded_argument(apply,topology_equal_chain(topology_guarded_argument(require_to_nat(topology_state),count,Y,false),topology_walk_fixed_natural(m,logic_from_truth(g,nextNatural))),graph,true));
  last=topology_equal_chain(logic_eq_symmetry(newEnd),topology_implication("append-walk-end",X,Y,logic_assume(g)));
  Theorem finalEdge=topology_equal_chain(topology_guarded_argument(ax,first,term(apply,graph,m),false),topology_guarded_argument(ax,last,unary(end,X),true));
  finalEdge=topology_equal_chain(topology_exact_under(g,fol_value(n,newEdges.y)),finalEdge);
  proof_profile_leave();
  proof_profile_enter("walk trace: assembly");
  Theorem combined=topology_equal_chain(topology_guarded_argument(sets.Union2,initialEdges,ctx_let(n,newEdges.y),false),topology_guarded_argument(sets.Union2,finalEdge,oldSum.y,true));
  enlarged=topology_equal_chain(enlarged,combined);
  Theorem initial=fol_object_congruence(topology_implication("append-walk-start",X,Y,logic_assume(g)),unary(sets.Singleton,context.Bvar0));
  Theorem result=topology_equal_chain(topology_exact_under(g,newOpen),topology_guarded_argument(sets.Union2,initial,newSum.y,false));
  result=topology_equal_chain(result,topology_guarded_argument(sets.Union2,enlarged,oldSum.x,true));
  result=topology_equal_chain(result,topology_exact_under(g,proof_symm(set_lattice_associative(true,oldSum.x,oldSum.y,term(ax,unary(end,X),v)))));
  result=topology_equal_chain(result,topology_exact_under(g,proof_congruence(sets.Union2,proof_symm(oldOpen),proof_refl(term(ax,unary(end,X),v)))));
  proof_profile_leave();
  result=walk_finish("append-walk-trace",result);
  fol_fold_end(&listfold);fol_fold_end(&appendfold);walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem append_walk_in(void) {
  require_topology_theorem(topology_state,jordan_challenge("append-walk-valid"));require_topology_theorem(topology_state,jordan_challenge("append-walk-trace"));
  FolFold folds[12],coordinate[8],axis[3],extra[6],more[2];walk_scopes(folds,coordinate,axis,extra);
  Symbol op=require_append_walk(topology_state),inside=require_walk_in(topology_state),trace=require_walk_trace(topology_state),ops[]={op,inside};
  for(unsigned i=0;i<2;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol point=unary(boolean.P0,Y),ambient=unary(boolean.P1,Y),edge=term(require_axis_trace(topology_state),unary(require_walk_end(topology_state),X),unary(require_to_cpx(topology_state),point));
  Symbol g=term(boolean.And,term(inside,X,ambient),term(boolean.And,term(require_axis_aligned(topology_state),unary(require_walk_end(topology_state),X),point),set_subset(edge,ambient)));
  Theorem parts=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(inside,X,ambient)),rest=logic_and_right(logic_assume(g));
  Theorem valid=topology_implication("append-walk-valid",X,point,bool_implications_conjoin(logic_and_left(parts),logic_and_left(rest)));
  Theorem subset=bool_implication_transitive(bool_implications_conjoin(logic_and_right(parts),logic_and_right(rest)),set_union_subset(unary(trace,X),edge,ambient));
  Theorem shape=topology_implication("append-walk-trace",X,point,logic_and_left(parts));
  subset=logic_eq_rewrite(subset,topology_guarded_argument(sets.Subset,logic_eq_symmetry(shape),ambient,false));
  Symbol walk=term(op,X,point);Theorem def=topology_opened(inside,walk,ambient);
  Theorem result=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(valid,subset),get_thm(def)->f),def);
  result=walk_finish("append-walk-in",result);
  for(int i=1;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem rectilinear_joined_append(void) {
  const char *deps[]={"append-walk-in","append-walk-start","append-walk-end"};for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));path_context_prepare();
  FolFold folds[12],coordinate[8],axis[3],extra[6],more[4];walk_scopes(folds,coordinate,axis,extra);
  Symbol op=require_append_walk(topology_state),inside=require_walk_in(topology_state),joined=require_rectilinear_joined(topology_state),end=require_walk_end(topology_state),aligned=require_axis_aligned(topology_state),ax=require_axis_trace(topology_state),ops[]={op,inside,joined,end};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),point=unary(boolean.P0,Y),ambient=unary(boolean.P1,Y),value=unary(require_to_cpx(topology_state),point);
  Symbol g=term(boolean.And,term(joined,X,ambient),term(boolean.And,term(aligned,b,point),set_subset(term(ax,b,value),ambient)));
  Theorem ex=logic_rewrite(logic_and_left(logic_assume(g)),topology_opened(joined,X,ambient));Symbol walk=fol_witness(get_thm(ex)->y,true);
  Theorem parts=fol_exists_eliminate(ex),in=logic_and_left(parts),ends=logic_and_right(parts),last=logic_and_right(ends),rest=logic_and_right(logic_assume(g));
  Theorem alignment=logic_eq_rewrite(logic_and_left(rest),topology_guarded_argument(aligned,logic_eq_symmetry(last),point,false));
  Theorem segment=topology_guarded_argument(ax,logic_eq_symmetry(last),value,false);
  Theorem subset=logic_eq_rewrite(logic_and_right(rest),topology_guarded_argument(sets.Subset,segment,ambient,false));
  Theorem appended=topology_implication("append-walk-in",walk,Y,bool_implications_conjoin(in,bool_implications_conjoin(alignment,subset)));
  Theorem valid=logic_and_left(logic_rewrite(in,topology_opened(inside,walk,ambient)));
  Theorem first=topology_equal_chain(topology_implication("append-walk-start",walk,point,valid),logic_and_left(ends));
  last=topology_implication("append-walk-end",walk,point,valid);
  Theorem def=topology_opened(joined,term(boolean.Pair,a,value),ambient);
  Theorem result=fol_exists_intro(get_thm(def)->f,term(op,walk,point),bool_implications_conjoin(appended,bool_implications_conjoin(first,last)));
  result=logic_rewrite_reverse(topology_matched(result,get_thm(def)->f),def);result=walk_finish("rectilinear-joined-append",result);
  for(int i=3;i>=0;--i)fol_fold_end(more+i);
  walk_end_scopes(folds,coordinate,axis,extra);return result;
}
static Theorem closed_rectangle_member(Symbol horizontal,Symbol vertical,Symbol point);
static Theorem axis_trace_convex(bool rectangle) {
  require_topology_theorem(topology_state,jordan_challenge(rectangle?"horizontal-segment-closed-rectangle":"horizontal-segment-ball"));require_topology_theorem(topology_state,jordan_challenge(rectangle?"vertical-segment-closed-rectangle":"vertical-segment-ball"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-roundtrip"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinate[8],extra[3];topology_axis_scopes(folds,coordinate,extra);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),center=unary(boolean.P0,Y),radius=unary(boolean.P1,Y),ball=term(rectangle?require_closed_rectangle(topology_state):require_plane_ball(topology_state),center,radius),aligned=require_axis_aligned(topology_state),curve=require_axis_curve(topology_state),trace=require_axis_trace(topology_state),pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state);
  Symbol rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),c=eq_value(rp,rq),d=eq_value(ip,iq),g=term(boolean.And,term(aligned,p,q),term(boolean.And,set_in(p,ball),set_in(q,ball)));
  Symbol v=term(require_vertical_segment(topology_state),term(boolean.Pair,ip,iq),rp),horizontal=term(require_horizontal_segment(topology_state),term(boolean.Pair,rp,rq),ip),points[]={p,q};
  Theorem members[]={logic_and_left(logic_and_right(logic_assume(g))),logic_and_right(logic_and_right(logic_assume(g)))},normalized[2];
  for(unsigned i=0;i<2;++i) {
    Theorem typed=logic_and_left(logic_rewrite(members[i],rectangle?closed_rectangle_member(center,radius,points[i]):ball_membership(points[i],center,radius)));
    Theorem eq=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",points[i],points[i])),complex_fixed(points[i],typed));
    normalized[i]=logic_eq_rewrite(members[i],topology_guarded_argument(sets.In,logic_eq_symmetry(eq),ball,false));
  }
  Theorem alternatives=logic_from_truth(g,boolean_tautology(term(boolean.Or,c,unary(boolean.Not,c)),1,&c)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,i?unary(boolean.Not,c):c);Theorem condition=logic_and_right(logic_assume(h)),same=condition;
    if(i) {
      Theorem align=logic_rewrite(logic_weaken(h,logic_and_left(logic_assume(g))),topology_opened(aligned,p,q));Symbol premise=term(boolean.And,term(boolean.Or,c,d),unary(boolean.Not,c)),atoms[]={c,d};
      same=logic_apply(logic_from_truth(h,boolean_tautology(term(boolean.Impl,premise,d),2,atoms)),topology_matched(bool_implications_conjoin(align,condition),premise));
    }
    Theorem coordinateEq=topology_guarded_argument(pair,same,i?rq:iq,i);
    Theorem second=logic_eq_rewrite(logic_weaken(h,normalized[1]),topology_guarded_argument(sets.In,logic_eq_symmetry(coordinateEq),ball,false));
    Theorem subset=topology_implication(rectangle?(i?"horizontal-segment-closed-rectangle":"vertical-segment-closed-rectangle"):(i?"horizontal-segment-ball":"vertical-segment-ball"),term(boolean.Pair,i?rp:ip,i?rq:iq),term(boolean.Pair,i?ip:rp,Y),bool_implications_conjoin(logic_weaken(h,normalized[0]),second));
    Theorem selected=topology_equal_chain(topology_exact_under(h,topology_opened(curve,p,q)),bool_implication_transitive(condition,topology_paste_selection(c,v,horizontal,!i)));
    FolFold imageFold;fol_fold_begin(&imageFold,require_curve_image(topology_state));
    Theorem image=fol_object_congruence(selected,unary(require_curve_image(topology_state),context.Bvar0));
    fol_fold_end(&imageFold);
    image=topology_equal_chain(topology_exact_under(h,topology_opened(trace,p,q)),image);
    Theorem transport=topology_guarded_argument(sets.Subset,logic_eq_symmetry(image),ball,false);
    branches[i]=logic_eq_rewrite(topology_matched(subset,topology_application(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  }
  Theorem result=logic_or_cases(alternatives,branches[0],branches[1]);topology_axis_end(folds,coordinate,extra);return result;
}
static Theorem axis_trace_ball(void){return axis_trace_convex(false);}
static Theorem axis_trace_closed_rectangle(void){return axis_trace_convex(true);}
static Theorem ball_corner_edges(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-corner"));require_topology_theorem(topology_state,jordan_challenge("axis-trace-ball"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-real"));require_complex_theorem(topology_state,complex_challenge("cpx-pair-imag"));
  FolFold folds[12],coordinate[8],axis[3];topology_axis_scopes(folds,coordinate,axis);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),center=unary(boolean.P0,Y),radius=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),center,radius),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),aligned=require_axis_aligned(topology_state);
  Symbol rp=unary(re,p),rq=unary(re,q),ip=unary(im,p),iq=unary(im,q),corner=term(require_complex_pair(topology_state),rq,ip),g=term(boolean.And,set_in(p,ball),set_in(q,ball));
  Theorem members[]={logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g))};
  Theorem middle=topology_implication("ball-corner",X,Y,logic_assume(g));
  Theorem real=topology_chain(complex_equation(topology_state,"cpx-pair-real",rq,ip),complex_coordinate_normalized(topology_state,false,q));
  Theorem imag=topology_chain(complex_equation(topology_state,"cpx-pair-imag",rq,ip),complex_coordinate_normalized(topology_state,true,p));
  Theorem alignment[2];alignment[0]=logic_or_intro(topology_exact_under(g,proof_symm(imag)),eq_value(rp,unary(re,corner)),true);
  alignment[1]=logic_or_intro(topology_exact_under(g,real),eq_value(unary(im,corner),iq),false);
  Theorem alignDefs[]={topology_opened(aligned,p,corner),topology_opened(aligned,corner,q)};
  for(unsigned i=0;i<2;++i)alignment[i]=logic_rewrite_reverse(topology_matched(alignment[i],get_thm(alignDefs[i])->f),alignDefs[i]);
  Theorem subsets[2];Symbol pairs[]={term(boolean.Pair,p,corner),term(boolean.Pair,corner,q)};
  for(unsigned i=0;i<2;++i)subsets[i]=topology_implication("axis-trace-ball",pairs[i],Y,bool_implications_conjoin(alignment[i],bool_implications_conjoin(i?middle:members[0],i?members[1]:middle)));
  Theorem result=bool_implications_conjoin(middle,bool_implications_conjoin(alignment[0],bool_implications_conjoin(alignment[1],bool_implications_conjoin(subsets[0],subsets[1]))));
  topology_axis_end(folds,coordinate,axis);return result;
}
static Theorem ball_rectilinear_joined(void) {
  const char *deps[]={"ball-corner-edges","rectilinear-joined-edge","rectilinear-joined-subset","rectilinear-joined-append"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cdeps[]={"cpx-pair-real","cpx-pair-imag","cpx-normalize"};for(unsigned i=0;i<3;++i)require_complex_theorem(topology_state,complex_challenge(cdeps[i]));
  FolFold folds[12],coordinate[8],axis[3],extra[6],joinedfold;walk_scopes(folds,coordinate,axis,extra);
  Symbol joined=require_rectilinear_joined(topology_state);proof_recipes_add_constructor(joined);fol_fold_begin(&joinedfold,joined);
  Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),center=unary(boolean.P0,Y),radius=unary(boolean.P1,Y),ball=term(require_plane_ball(topology_state),center,radius),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),ax=require_axis_trace(topology_state);
  Symbol rq=unary(re,q),ip=unary(im,p),corner=term(require_complex_pair(topology_state),rq,ip),g=term(boolean.And,set_in(p,ball),set_in(q,ball));
  Theorem members[]={logic_and_left(logic_assume(g)),logic_and_right(logic_assume(g))},fixed[3];Symbol points[]={p,q};
  for(unsigned i=0;i<2;++i)fixed[i]=complex_fixed(points[i],logic_and_left(logic_rewrite(members[i],ball_membership(points[i],center,radius))));
  Theorem geometry=topology_implication("ball-corner-edges",X,Y,logic_assume(g)),middle=logic_and_left(geometry);
  fixed[2]=complex_fixed(corner,logic_and_left(logic_rewrite(middle,ball_membership(corner,center,radius))));
  Theorem rest=logic_and_right(geometry),alignment[2]={logic_and_left(rest),logic_and_left(logic_and_right(rest))};
  rest=logic_and_right(logic_and_right(rest));Theorem subsets[2]={logic_and_left(rest),logic_and_right(rest)};
  Symbol pairs[]={term(boolean.Pair,p,corner),term(boolean.Pair,corner,q)};
  Theorem route=topology_implication("rectilinear-joined-edge",p,corner,alignment[0]);
  Theorem endpoints=logic_eq_congruence(boolean.Pair,fixed[0],fixed[2]);
  route=logic_eq_rewrite(route,topology_guarded_argument(joined,endpoints,term(ax,p,corner),false));
  route=topology_implication("rectilinear-joined-subset",pairs[0],term(boolean.Pair,term(ax,p,corner),ball),bool_implications_conjoin(route,subsets[0]));
  Theorem segment=topology_guarded_argument(ax,logic_eq_symmetry(fixed[1]),corner,true);
  subsets[1]=logic_eq_rewrite(subsets[1],topology_guarded_argument(sets.Subset,segment,ball,false));
  route=topology_implication("rectilinear-joined-append",pairs[0],term(boolean.Pair,q,ball),bool_implications_conjoin(route,bool_implications_conjoin(alignment[1],subsets[1])));
  endpoints=topology_guarded_argument(boolean.Pair,fixed[1],p,true);
  route=logic_eq_rewrite(route,topology_guarded_argument(joined,endpoints,ball,false));
  Theorem unpack=topology_chain(topology_opened(joined,term(boolean.Pair,p,q),ball),proof_symm(topology_opened(joined,X,ball)));
  route=logic_rewrite(route,unpack);route=walk_finish("ball-rectilinear-joined",route);
  fol_fold_end(&joinedfold);walk_end_scopes(folds,coordinate,axis,extra);return route;
}
static Theorem ball_rectilinear_extension(void) {
  require_topology_theorem(topology_state,jordan_challenge("ball-corner-edges"));require_topology_theorem(topology_state,jordan_challenge("rectilinear-joined-append"));require_complex_theorem(topology_state,complex_challenge("cpx-normalize"));
  FolFold folds[12],coordinate[8],axis[3],extra[6],joinedfold;walk_scopes(folds,coordinate,axis,extra);
  Symbol joined=require_rectilinear_joined(topology_state),ax=require_axis_trace(topology_state);proof_recipes_add_constructor(joined);fol_fold_begin(&joinedfold,joined);
  Symbol ends=unary(boolean.P0,X),a=unary(boolean.P0,ends),p=unary(boolean.P1,ends),q=unary(boolean.P1,X),parameters=unary(boolean.P0,Y),ambient=unary(boolean.P1,Y),center=unary(boolean.P0,parameters),radius=unary(boolean.P1,parameters),ball=term(require_plane_ball(topology_state),center,radius);
  Symbol corner=term(require_complex_pair(topology_state),unary(require_complex_real_part(topology_state),q),unary(require_complex_imag_part(topology_state),p));
  Symbol g=term(boolean.And,term(joined,ends,ambient),term(boolean.And,set_in(p,ball),term(boolean.And,set_in(q,ball),set_subset(ball,ambient))));
  Theorem assumptions=logic_assume(g),rest=logic_and_right(assumptions),firstMember=logic_and_left(rest),lastMember=logic_and_left(logic_and_right(rest)),inclusion=logic_and_right(logic_and_right(rest));
  Theorem geometry=topology_implication("ball-corner-edges",term(boolean.Pair,p,q),parameters,bool_implications_conjoin(firstMember,lastMember)),middle=logic_and_left(geometry);
  rest=logic_and_right(geometry);Theorem alignment[2]={logic_and_left(rest),logic_and_left(logic_and_right(rest))};
  rest=logic_and_right(logic_and_right(rest));Theorem subsets[2]={logic_and_left(rest),logic_and_right(rest)},members[]={middle,lastMember};
  Symbol from[]={p,corner},to[]={corner,q};Theorem route=logic_and_left(assumptions);
  for(unsigned i=0;i<2;++i) {
    Theorem subset=topology_subset_chain(term(ax,from[i],to[i]),ball,ambient,subsets[i],inclusion);
    Theorem fixed=complex_fixed(to[i],logic_and_left(logic_rewrite(members[i],ball_membership(to[i],center,radius))));
    Theorem trace=topology_guarded_argument(ax,logic_eq_symmetry(fixed),from[i],true);
    subset=logic_eq_rewrite(subset,topology_guarded_argument(sets.Subset,trace,ambient,false));
    route=topology_implication("rectilinear-joined-append",i?term(boolean.Pair,a,corner):ends,term(boolean.Pair,to[i],ambient),bool_implications_conjoin(route,bool_implications_conjoin(alignment[i],subset)));
    route=logic_eq_rewrite(route,topology_guarded_argument(joined,topology_guarded_argument(boolean.Pair,fixed,a,true),ambient,false));
  }
  route=walk_finish("ball-rectilinear-extension",route);
  fol_fold_end(&joinedfold);walk_end_scopes(folds,coordinate,axis,extra);return route;
}
