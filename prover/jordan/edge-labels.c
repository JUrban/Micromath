#include "prover/topology/internal.h"
#include "frame-view.h"

typedef struct { FolFold uniform[12],named[10]; } LabelScopes;
static void label_scopes(LabelScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_grid_point_components(topology_state),require_grid_cells(topology_state),
    require_grid_cell(topology_state),require_grid_cell_record(topology_state),
    require_grid_cell_point(topology_state),require_path_component(topology_state),
    require_closed_rectangle(topology_state),require_next_coordinate(topology_state),
    require_complex_pair(topology_state),require_real(topology_state)};
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(s->named+i,ops[i]);}
}
static void label_end(LabelScopes *s) {
  for(int i=9;i>=0;--i)fol_fold_end(s->named+i);
  topology_uniform_end(s->uniform);
}
static ThmBody label_statement(const char *name) {
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
}
static Theorem label_eq_rewrite(Theorem fact,Theorem equal) {
  ThmBody eq=topology_application(get_thm(equal)->y,equality_axioms.Eq);
  return logic_eq_rewrite(fol_align_conclusion(fact,eq.x),equal);
}
static Theorem label_select_membership(Symbol value,Symbol cells,Symbol predicate) {
  Theorem membership=set_select_membership(value,cells,predicate);
  Theorem evaluated=fol_evaluate(value,predicate);
  return topology_chain(membership,proof_congruence(boolean.And,proof_refl(set_in(value,cells)),evaluated));
}

/* Repacking the input of nextCoordinate is valid because its definition reads
 * only projections; this explicitly proves the conversion instead of pair eta. */
static Theorem label_repack_next(Theorem fact,Symbol span,Symbol set) {
  Symbol next=require_next_coordinate(topology_state);
  Symbol packed=term(boolean.Pair,unary(boolean.P0,span),unary(boolean.P1,span));
  Theorem original=topology_opened(next,span,set),canonical=topology_opened(next,packed,set);
  return fol_rewrite_reverse(fol_rewrite(fact,original),canonical);
}

static Theorem edge_point_components(bool vertical,const char *name) {
  const char *classification=vertical?"vertical-edge-cell-classification":"horizontal-edge-cell-classification";
  const char *deps[]={classification,"grid-cells-valid","grid-cell-record-member","grid-cell-record-geometry"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  LabelScopes scopes;label_scopes(&scopes);
  ThmBody statement=label_statement(name);Symbol g=statement.x;
  Symbol triple=boolean.P0,span=unary(boolean.P0,boolean.P1),t=unary(boolean.P1,boolean.P1);
  Symbol a=unary(boolean.P0,triple),b=unary(boolean.P0,unary(boolean.P1,triple)),c=unary(boolean.P1,unary(boolean.P1,triple));
  Symbol d=unary(boolean.P0,span),e=unary(boolean.P1,span),grid=unary(boolean.P0,Y),ambient=unary(boolean.P1,Y);
  Symbol pair=require_complex_pair(topology_state),point=require_grid_cell_point(topology_state),component=require_path_component(topology_state);
  Symbol cell=require_grid_cell(topology_state),record=require_grid_cell_record(topology_state),closed=require_closed_rectangle(topology_state);
  Symbol p=term(pair,vertical?b:t,vertical?t:b),side[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)},canonicalSpan=term(boolean.Pair,d,e),candidates[2],components[2];
  for(unsigned i=0;i<2;++i){
    candidates[i]=term(boolean.Pair,vertical?side[i]:canonicalSpan,vertical?canonicalSpan:side[i]);
    components[i]=term(component,unary(point,candidates[i]),ambient);
  }
  Symbol cells=unary(require_grid_cells(topology_state),grid),label=term(require_grid_point_components(topology_state),p,Y),pairSet=set_upair(components[0],components[1]);
  Symbol predicate=set_in(ctx_lift(p),term(closed,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
  Symbol selected=set_select(cells,predicate),body=term(component,unary(point,context.Bvar0),ctx_lift(ambient));
  Theorem definition=topology_opened(require_grid_point_components(topology_state),p,Y);
  definition=topology_chain(definition,fol_equal(get_thm(definition)->f,set_image(selected,body)));
  Theorem given=logic_assume(g),coords=logic_and_left(given),interior=logic_and_right(given),valid[2];
  Theorem normals=logic_and_left(coords),tangent=label_repack_next(logic_and_right(coords),span,unary(vertical?boolean.P1:boolean.P0,grid));
  for(unsigned i=0;i<2;++i){
    Theorem normal=i?logic_and_right(normals):logic_and_left(normals);
    Theorem shape=bool_implications_conjoin(vertical?normal:tangent,vertical?tangent:normal);
    valid[i]=fol_rewrite_reverse(shape,topology_opened(cell,candidates[i],grid));
  }
  Theorem directions[2];
  for(unsigned direction=0;direction<2;++direction){
    Symbol from=direction?pairSet:label,to=direction?label:pairSet,z=set_subset_witness(from,to);
    Symbol h=term(boolean.And,g,set_in(z,from));Theorem member=logic_and_right(logic_assume(h));
    Theorem membership=topology_chain(proof_congruence(sets.In,proof_refl(z),definition),set_image_membership(z,selected,body));
    Theorem result;
    if(!direction){
      Theorem ex=fol_rewrite(member,membership);Symbol witness=fol_witness(get_thm(ex)->y,true);
      Theorem at=fol_exists_eliminate(ex),selection=fol_rewrite(logic_and_left(at),label_select_membership(witness,cells,predicate));
      Theorem cellValid=topology_implication("grid-cells-valid",grid,witness,logic_and_left(selection));
      Theorem law=topology_implication(classification,X,term(boolean.Pair,grid,witness),
        bool_implications_conjoin(logic_weaken(h,coords),bool_implications_conjoin(logic_weaken(h,interior),cellValid)));
      Theorem alternatives=label_eq_rewrite(logic_and_right(selection),law);
      ThmBody cases=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol conditions[]={cases.x,cases.y};Theorem branches[2];
      Theorem geometry=logic_and_right(logic_from_truth(h,topology_truth("grid-cell-record-geometry",witness,witness)));
      for(unsigned i=0;i<2;++i){
        Symbol k=term(boolean.And,h,conditions[i]);Theorem same=logic_and_right(logic_assume(k));
        Theorem pointSame=fol_object_congruence(same,unary(point,context.Bvar0));
        pointSame=topology_equal_chain(logic_eq_symmetry(logic_weaken(k,geometry)),pointSame);
        Theorem compSame=topology_guarded_argument(component,pointSame,ambient,false);
        Theorem equal=topology_equal_chain(logic_weaken(k,logic_and_right(at)),compSame);
        branches[i]=fol_rewrite_reverse(logic_or_intro(fol_align_conclusion(equal,eq_value(z,components[i])),eq_value(z,components[1-i]),i!=0),set_upair_membership(z,components[0],components[1]));
      }
      result=logic_or_cases(alternatives,branches[0],branches[1]);
    }else{
      Theorem alternatives=fol_rewrite(member,set_upair_membership(z,components[0],components[1]));
      ThmBody cases=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol conditions[]={cases.x,cases.y};Theorem branches[2];
      for(unsigned i=0;i<2;++i){
        Symbol k=term(boolean.And,h,conditions[i]),chosen=candidates[i],rec=unary(record,chosen);
        Theorem canonical=topology_opened(record,chosen,chosen);
        canonical=topology_chain(canonical,fol_equal(get_thm(canonical)->f,chosen));
        Theorem catalog=topology_implication("grid-cell-record-member",chosen,grid,logic_weaken(k,valid[i]));
        catalog=fol_rewrite(catalog,proof_congruence(sets.In,canonical,proof_refl(cells)));
        Theorem eq=topology_exact_under(k,canonical);
        Theorem either=logic_or_intro(eq,eq_value(rec,candidates[1-i]),i!=0);
        Theorem law=topology_implication(classification,X,term(boolean.Pair,grid,chosen),
          bool_implications_conjoin(logic_weaken(k,coords),bool_implications_conjoin(logic_weaken(k,interior),logic_weaken(k,valid[i]))));
        Theorem contains=label_eq_rewrite(either,logic_eq_symmetry(law));
        Theorem selection=fol_rewrite_reverse(bool_implications_conjoin(catalog,contains),label_select_membership(chosen,cells,predicate));
        Theorem exists=fol_exists_intro(get_thm(membership)->f,chosen,bool_implications_conjoin(selection,logic_and_right(logic_assume(k))));
        branches[i]=fol_rewrite_reverse(exists,membership);
      }
      result=logic_or_cases(alternatives,branches[0],branches[1]);
    }
    directions[direction]=set_subset_intro(from,to,logic_curry(result));
  }
  Theorem result=fol_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(label,pairSet));
  label_end(&scopes);return result;
}
static Theorem vertical_edge_point_components(void){return edge_point_components(true,"vertical-edge-point-components");}
static Theorem horizontal_edge_point_components(void){return edge_point_components(false,"horizontal-edge-point-components");}

static Theorem real_midpoint_diagonal(void) {
  require_topology_theorem(topology_state,jordan_challenge("unit-midpoint"));
  const char *deps[]={"real-distributive","real-mul-assoc","real-mul-one"};
  for(unsigned i=0;i<3;++i)require_real_theorem(topology_state,real_challenge(deps[i]));
  FolFold uniform[12],extra[2];topology_uniform_scopes(uniform);
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),one=boolean.True;
  proof_recipes_add_constructor(mul);proof_recipes_add_constructor(inv);
  fol_fold_begin(extra,mul);fol_fold_begin(extra+1,inv);
  Symbol two=term(add,one,one),half=unary(inv,two);
  Theorem expansion=real_equation(topology_state,"real-distributive",term(boolean.Pair,X,one),one);
  Theorem oneProduct=real_equation(topology_state,"real-mul-one",X,X);
  expansion=topology_chain(expansion,proof_congruence(add,oneProduct,oneProduct));
  expansion=topology_chain(expansion,real_add_inputs_normalized(topology_state,X,X));
  Theorem start=proof_congruence(mul,proof_symm(expansion),proof_refl(half));
  start=topology_chain(start,real_equation(topology_state,"real-mul-assoc",term(boolean.Pair,X,two),half));
  Theorem facts=logic_from_truth(one,topology_truth("unit-midpoint",X,Y));
  Theorem unit=logic_and_right(logic_and_right(logic_and_right(facts)));
  Theorem result=topology_equal_chain(topology_exact_under(one,start),topology_guarded_argument(mul,unit,X,true));
  result=topology_equal_chain(result,topology_exact_under(one,oneProduct));
  result=logic_close(result);fol_fold_end(extra+1);fol_fold_end(extra);topology_uniform_end(uniform);return result;
}
static Theorem real_midpoint_bounds(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-midpoint-diagonal"));
  real_ordered_product_prepare(topology_state);
  require_real_theorem(topology_state,real_challenge("real-mul-valid"));
  FolFold uniform[12],extra[2];topology_uniform_scopes(uniform);
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),lt=require_real_less(topology_state);
  proof_recipes_add_constructor(mul);proof_recipes_add_constructor(inv);
  fol_fold_begin(extra,mul);fol_fold_begin(extra+1,inv);
  Symbol sum=term(add,X,Y),half=unary(inv,term(add,boolean.True,boolean.True)),mean=term(mul,sum,half),g=term(lt,X,Y);
  Theorem facts=logic_from_truth(g,topology_truth("unit-midpoint",X,Y)),positive=logic_and_left(logic_and_right(facts));
  Theorem lower=topology_strict_add(X,Y,X,logic_assume(g));
  lower=fol_rewrite(lower,proof_congruence(lt,proof_refl(term(add,X,X)),real_equation(topology_state,"real-add-comm",Y,X)));
  lower=real_strict_multiply(topology_state,term(add,X,X),sum,half,lower,positive);
  Theorem upper=real_strict_multiply(topology_state,sum,term(add,Y,Y),half,topology_strict_add(X,Y,Y,logic_assume(g)),positive);
  Theorem left=topology_exact_truth(topology_truth("real-midpoint-diagonal",X,X)),right=topology_exact_truth(topology_truth("real-midpoint-diagonal",Y,Y));
  lower=fol_rewrite(lower,proof_congruence(lt,left,proof_refl(mean)));
  upper=fol_rewrite(upper,proof_congruence(lt,proof_refl(mean),right));
  Symbol to=require_to_real(topology_state);
  Theorem norm=real_operation_normalized(topology_state,mul,sum,half);
  Theorem lowerNorm=proof_congruence(lt,proof_refl(unary(to,X)),proof_symm(norm));
  lower=fol_rewrite(lower,topology_chain(lowerNorm,real_comparison_inputs_normalized(topology_state,lt,X,mean)));
  Theorem upperNorm=proof_congruence(lt,proof_symm(norm),proof_refl(unary(to,Y)));
  upper=fol_rewrite(upper,topology_chain(upperNorm,real_comparison_inputs_normalized(topology_state,lt,mean,Y)));
  Theorem valid=logic_from_truth(g,real_truth(topology_state,"real-mul-valid",sum,half));
  Theorem result=bool_implications_conjoin(valid,bool_implications_conjoin(lower,upper));
  fol_fold_end(extra+1);fol_fold_end(extra);topology_uniform_end(uniform);return result;
}
static Theorem edge_midpoint_reverse(void) {
  require_real_theorem(topology_state,real_challenge("real-add-comm"));
  FolFold uniform[12],extra[3];topology_uniform_scopes(uniform);
  Symbol mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),pair=require_complex_pair(topology_state),ops[]={mul,inv,pair};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol midpoint=require_edge_midpoint(topology_state),rev=term(boolean.Pair,boolean.P1,boolean.P0),coordinates[]={require_complex_real_part(topology_state),require_complex_imag_part(topology_state)};
  Symbol half=unary(inv,term(require_real_add(topology_state),boolean.True,boolean.True));Theorem equations[2];
  for(unsigned i=0;i<2;++i)equations[i]=proof_congruence(mul,real_equation(topology_state,"real-add-comm",unary(coordinates[i],boolean.P1),unary(coordinates[i],boolean.P0)),proof_refl(half));
  Theorem result=topology_chain(topology_opened(midpoint,rev,rev),proof_congruence(pair,equations[0],equations[1]));
  result=eq_introduce(topology_chain(result,proof_symm(topology_opened(midpoint,X,X))));
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(uniform);return result;
}
static Symbol label_mean(Symbol a,Symbol b) {
  Symbol add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state);
  return term(mul,term(add,a,b),unary(inv,term(add,boolean.True,boolean.True)));
}
static Theorem axis_edge_midpoint(void) {
  require_topology_theorem(topology_state,jordan_challenge("real-midpoint-diagonal"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-real"));
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-imag"));
  FolFold uniform[12],extra[3];topology_uniform_scopes(uniform);
  Symbol midpoint=require_edge_midpoint(topology_state),pair=require_complex_pair(topology_state),add=require_real_add(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),ops[]={pair,mul,inv};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol b=boolean.P0,d=unary(boolean.P0,boolean.P1),e=unary(boolean.P1,boolean.P1),mean=label_mean(d,e),half=unary(inv,term(add,boolean.True,boolean.True));Theorem directions[2];
  for(unsigned orientation=0;orientation<2;++orientation){
    bool vertical=!orientation;Symbol xs[]={vertical?b:d,vertical?b:e},ys[]={vertical?d:b,vertical?e:b};
    Symbol edge=term(boolean.Pair,term(pair,xs[0],ys[0]),term(pair,xs[1],ys[1]));Theorem coordinates[2];
    for(unsigned i=0;i<2;++i){
      const char *law=i?"cpx-pair-imag":"cpx-pair-real";Symbol *values=i?ys:xs;
      Theorem first=complex_equation(topology_state,law,xs[0],ys[0]),second=complex_equation(topology_state,law,xs[1],ys[1]);
      Theorem sum=proof_congruence(add,first,second);
      sum=topology_chain(sum,real_add_inputs_normalized(topology_state,values[0],values[1]));
      coordinates[i]=proof_congruence(mul,sum,proof_refl(half));
      if(i==orientation)coordinates[i]=topology_chain(coordinates[i],topology_exact_truth(topology_truth("real-midpoint-diagonal",b,b)));
    }
    Theorem result=topology_chain(topology_opened(midpoint,edge,edge),proof_congruence(pair,coordinates[0],coordinates[1]));
    result=topology_chain(result,complex_pair_input_normalized(topology_state,vertical?b:mean,vertical?mean:b,!vertical));
    directions[orientation]=topology_exact_under(boolean.True,result);
  }
  Theorem result=logic_close(bool_implications_conjoin(directions[0],directions[1]));
  for(int i=2;i>=0;--i)fol_fold_end(extra+i);
  topology_uniform_end(uniform);return result;
}
/* Use the same four oriented coordinate cases as gridEdgeC.  The
 * midpoint and interior read only endpoint projections; no pair eta is used. */
static Theorem grid_edge_midpoint_interior(void) {
  const char *deps[]={"axis-edge-midpoint","real-midpoint-bounds","horizontal-edge-interior-point","vertical-edge-interior-point","axis-trace-symmetric","grid-edge-aligned","edge-midpoint-reverse"};
  for(unsigned i=0;i<7;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *cd[]={"cpx-pair-roundtrip","cpx-normalize","cpx-set-membership","cpx-real-valid","cpx-imag-valid"};
  for(unsigned i=0;i<5;++i)require_complex_theorem(topology_state,complex_challenge(cd[i]));
  LabelScopes scopes;label_scopes(&scopes);FolFold folds[8];
  Symbol edge=require_grid_edge(topology_state),inside=require_grid_edge_interior(topology_state),mid=require_edge_midpoint(topology_state),neighbor=require_grid_neighbor(topology_state),next=require_next_coordinate(topology_state),axis=require_axis_trace(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),pair=require_complex_pair(topology_state);
  FolOperator ops[]={{edge,0,-1},{inside,0,1},{mid,0,1},{neighbor,0,-1},{next,0,-1},{axis,0,-1},{re,0,1},{im,0,1}};fol_operators_begin(folds,8,ops);
  Symbol g=term(edge,X,Y),p[]={boolean.P0,boolean.P1};
  Theorem parts=fol_rewrite(logic_assume(g),topology_opened(edge,X,Y)),types=logic_and_left(parts),choices=logic_and_right(parts),reconstruct[2];
  for(unsigned i=0;i<2;++i) {
    Theorem ty=fol_rewrite(i?logic_and_right(types):logic_and_left(types),complex_equation(topology_state,"cpx-set-membership",p[i],p[i]));
    Theorem fixed=fol_apply_bounded(logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",p[i],p[i])),ty,NULL);
    reconstruct[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",p[i],p[i])),fixed);
  }
  ThmBody ors=topology_application(get_thm(choices)->y,boolean.Or);Symbol cond[]={ors.x,ors.y};Theorem answers[2];
  for(unsigned orient=0;orient<2;++orient) {
    bool vertical=!orient;Symbol h=term(boolean.And,g,cond[orient]),moving=vertical?im:re,fixedOp=vertical?re:im,c=unary(fixedOp,p[0]),v[]={unary(moving,p[0]),unary(moving,p[1])},coords=unary(vertical?boolean.P1:boolean.P0,Y);
    Theorem local=logic_and_right(logic_assume(h)),equal=logic_and_left(local),adj=logic_and_right(logic_and_right(local));
    Theorem direction=fol_rewrite(adj,topology_opened(neighbor,term(boolean.Pair,v[0],v[1]),coords));
    ThmBody ds=topology_application(get_thm(direction)->y,boolean.Or);Symbol dc[]={ds.x,ds.y};Theorem branches[2];
    Theorem ends[2];ends[0]=logic_weaken(h,reconstruct[0]);
    Theorem change=topology_guarded_argument(pair,equal,v[1],!vertical);
    ends[1]=topology_equal_chain(change,logic_weaken(h,reconstruct[1]));
    for(unsigned reverse=0;reverse<2;++reverse) {
      Symbol k=term(boolean.And,h,dc[reverse]),a=v[reverse],b=v[1-reverse],mean=label_mean(a,b),span=term(boolean.Pair,a,b);
      Theorem ordered=fol_rewrite(logic_and_right(logic_assume(k)),topology_opened(next,span,coords));
      Theorem bounds=topology_implication("real-midpoint-bounds",a,b,logic_and_left(logic_and_right(logic_and_right(ordered))));
      Theorem ct=logic_from_truth(k,complex_truth(topology_state,vertical?"cpx-real-valid":"cpx-imag-valid",p[0],p[0]));
      Theorem premise=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(ordered),bool_implications_conjoin(ct,logic_and_left(bounds))),logic_and_right(bounds));
      Theorem hit=topology_implication(vertical?"vertical-edge-interior-point":"horizontal-edge-interior-point",span,term(boolean.Pair,c,mean),premise);
      Symbol ep[]={term(pair,vertical?c:a,vertical?a:c),term(pair,vertical?c:b,vertical?b:c)},canonical=term(boolean.Pair,ep[0],ep[1]);
      Theorem midpoint=logic_from_truth(k,topology_truth("axis-edge-midpoint",term(boolean.Pair,c,span),Y));midpoint=vertical?logic_and_left(midpoint):logic_and_right(midpoint);
      hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,logic_eq_symmetry(midpoint),unary(inside,canonical),false),NULL);
      Theorem packed=logic_eq_congruence(boolean.Pair,logic_weaken(k,ends[reverse]),logic_weaken(k,ends[1-reverse]));
      Symbol body=set_in(unary(mid,context.Bvar0),unary(inside,context.Bvar0));
      proof_profile_enter("midpoint: endpoint reconstruction");
      hit=fol_eq_rewrite_bounded(hit,fol_predicate_congruence(packed,body),NULL);
      proof_profile_leave();
      if(reverse) {
        proof_profile_enter("midpoint: reverse interior");
        FolFold expose;fol_unfold_begin(&expose,inside);
        Symbol rev=term(boolean.Pair,p[1],p[0]),oldTrace=term(axis,p[0],p[1]);
        Theorem aligned=topology_implication("grid-edge-aligned",X,Y,logic_weaken(k,logic_assume(g)));
        Theorem traceEq=topology_implication("axis-trace-symmetric",p[0],p[1],aligned);
        Theorem setEq=fol_object_congruence(logic_eq_symmetry(traceEq),set_difference(context.Bvar0,ctx_lift(set_upair(p[1],p[0]))));
        Theorem up=topology_exact_under(k,set_upair_commutative(p[1],p[0]));
        setEq=topology_equal_chain(setEq,fol_object_congruence(up,set_difference(ctx_lift(oldTrace),context.Bvar0)));
        setEq=topology_equal_chain(topology_exact_under(k,topology_opened(inside,rev,rev)),setEq);
        setEq=topology_equal_chain(setEq,topology_exact_under(k,proof_symm(topology_opened(inside,X,X))));
        hit=fol_eq_rewrite_bounded(hit,topology_guarded_argument(sets.In,setEq,unary(mid,rev),true),NULL);
        hit=fol_rewrite(hit,proof_congruence(sets.In,topology_exact_truth(topology_truth("edge-midpoint-reverse",X,Y)),proof_refl(unary(inside,X))));
        fol_fold_end(&expose);proof_profile_leave();
      }
      proof_profile_enter("midpoint: original record");
      FolFold records[2];fol_unfold_begin(records,mid);fol_unfold_begin(records+1,inside);
      branches[reverse]=fol_align_conclusion_bounded(hit,set_in(unary(mid,X),unary(inside,X)),NULL);
      fol_fold_end(records+1);fol_fold_end(records);
      proof_profile_leave();
    }
    answers[orient]=logic_or_cases(direction,branches[0],branches[1]);
  }
  Theorem result=logic_or_cases(choices,answers[0],answers[1]);fol_operators_end(folds,8);label_end(&scopes);return result;
}
static Theorem edge_components(bool vertical,const char *name) {
  const char *pointLaw=vertical?"vertical-edge-point-components":"horizontal-edge-point-components";
  const char *deps[]={pointLaw,"axis-edge-midpoint","real-midpoint-bounds"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  LabelScopes scopes;label_scopes(&scopes);FolFold extra[4];
  Symbol edgeLabels=require_grid_edge_components(topology_state),midpoint=require_edge_midpoint(topology_state),mul=require_real_mul(topology_state),inv=require_real_inv(topology_state),ops[]={edgeLabels,midpoint,mul,inv};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  Symbol triple=boolean.P0,span=boolean.P1,b=unary(boolean.P0,unary(boolean.P1,triple)),d=unary(boolean.P0,span),e=unary(boolean.P1,span),grid=unary(boolean.P0,Y);
  Symbol pair=require_complex_pair(topology_state),edge=term(boolean.Pair,term(pair,vertical?b:d,vertical?d:b),term(pair,vertical?b:e,vertical?e:b));
  Symbol mean=label_mean(d,e),g=label_statement(name).x;Theorem given=logic_assume(g);
  Theorem detail=fol_rewrite(logic_and_right(given),topology_opened(require_next_coordinate(topology_state),span,unary(vertical?boolean.P1:boolean.P0,grid)));
  Theorem bounds=topology_implication("real-midpoint-bounds",d,e,logic_and_left(logic_and_right(logic_and_right(detail))));
  Theorem target=topology_implication(pointLaw,term(boolean.Pair,triple,term(boolean.Pair,span,mean)),Y,bool_implications_conjoin(given,bounds));
  Theorem both=logic_from_truth(g,topology_truth("axis-edge-midpoint",term(boolean.Pair,b,span),Y));
  Theorem middle=vertical?logic_and_left(both):logic_and_right(both);
  Theorem evaluated=topology_guarded_argument(require_grid_point_components(topology_state),middle,Y,false);
  Theorem result=topology_equal_chain(topology_exact_under(g,topology_opened(edgeLabels,edge,Y)),topology_equal_chain(evaluated,target));
  for(int i=3;i>=0;--i)fol_fold_end(extra+i);
  label_end(&scopes);return result;
}
static Theorem vertical_edge_components(void){return edge_components(true,"vertical-edge-components");}
static Theorem horizontal_edge_components(void){return edge_components(false,"horizontal-edge-components");}
static Theorem grid_edge_components_reverse(void) {
  require_topology_theorem(topology_state,jordan_challenge("edge-midpoint-reverse"));
  LabelScopes scopes;label_scopes(&scopes);
  Symbol labels=require_grid_edge_components(topology_state),pointLabels=require_grid_point_components(topology_state),rev=term(boolean.Pair,boolean.P1,boolean.P0);
  Theorem reverse=topology_exact_truth(topology_truth("edge-midpoint-reverse",X,Y));
  Theorem result=topology_chain(topology_opened(labels,rev,Y),proof_congruence(pointLabels,reverse,proof_refl(Y)));
  result=eq_introduce(topology_chain(result,proof_symm(topology_opened(labels,X,Y))));
  label_end(&scopes);return result;
}
static Theorem edge_label_record(Symbol edge,Symbol data) {
  Symbol midpoint=require_edge_midpoint(topology_state),labels=require_grid_edge_components(topology_state),pointLabels=require_grid_point_components(topology_state);
  Symbol packed=term(boolean.Pair,unary(boolean.P0,edge),unary(boolean.P1,edge));
  Theorem original=topology_opened(midpoint,edge,edge),canonical=topology_opened(midpoint,packed,packed);
  Theorem equal=topology_chain(original,proof_symm(canonical));
  Theorem result=topology_chain(topology_opened(labels,edge,data),proof_congruence(pointLabels,equal,proof_refl(data)));
  return topology_chain(result,proof_symm(topology_opened(labels,packed,data)));
}
static Theorem grid_edge_components_same(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-components-reverse"));
  LabelScopes scopes;label_scopes(&scopes);FolFold labelFold;
  Symbol labels=require_grid_edge_components(topology_state),same=require_same_grid_edge(topology_state),edges[]={boolean.P0,boolean.P1};
  proof_recipes_add_constructor(labels);fol_fold_begin(&labelFold,labels);
  Symbol g=term(same,edges[0],edges[1]);
  Theorem cases=fol_rewrite(logic_assume(g),topology_opened(same,edges[0],edges[1]));
  ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);Symbol conditions[]={choices.x,choices.y};Theorem branches[2];
  Theorem first=edge_label_record(edges[0],Y),second=edge_label_record(edges[1],Y);
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,conditions[i]);Theorem selected=logic_and_right(logic_assume(h));
    Theorem endpoints=logic_eq_congruence(boolean.Pair,logic_and_left(selected),logic_and_right(selected));
    Theorem result=topology_equal_chain(topology_exact_under(h,first),topology_guarded_argument(labels,endpoints,Y,false));
    Theorem finish=i?topology_exact_truth(topology_truth("grid-edge-components-reverse",edges[1],Y)):proof_symm(second);
    branches[i]=topology_equal_chain(result,topology_exact_under(h,finish));
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);fol_fold_end(&labelFold);label_end(&scopes);return result;
}
static Theorem grid_vertex_labels(void) {
  require_topology_theorem(topology_state,jordan_challenge("vertical-edge-components"));
  require_topology_theorem(topology_state,jordan_challenge("horizontal-edge-components"));
  LabelScopes scopes;label_scopes(&scopes);FolFold labelFold;
  Symbol labels=require_grid_edge_components(topology_state);proof_recipes_add_constructor(labels);fol_fold_begin(&labelFold,labels);
  Symbol triples[]={boolean.P0,boolean.P1},spans[2][2];
  for(unsigned i=0;i<2;++i){
    Symbol a=unary(boolean.P0,triples[i]),b=unary(boolean.P0,unary(boolean.P1,triples[i])),c=unary(boolean.P1,unary(boolean.P1,triples[i]));
    spans[i][0]=term(boolean.Pair,a,b);spans[i][1]=term(boolean.Pair,b,c);
  }
  Symbol g=label_statement("grid-vertex-labels").x;Theorem given=logic_assume(g),axes[]={logic_and_left(given),logic_and_right(given)},sides[4];
  for(unsigned i=0;i<4;++i){
    bool vertical=!(i&1);unsigned tangent=vertical?1:0,normal=1-tangent,index=i==1 || i==2;
    Theorem next=index?logic_and_right(axes[tangent]):logic_and_left(axes[tangent]);
    sides[i]=topology_implication(vertical?"vertical-edge-components":"horizontal-edge-components",term(boolean.Pair,triples[normal],spans[tangent][index]),Y,bool_implications_conjoin(axes[normal],next));
    if(i>=2){
      ThmBody equality=topology_application(get_thm(sides[i])->y,equality_axioms.Eq),pair=topology_application(equality.y,sets.Upair);
      sides[i]=topology_equal_chain(sides[i],topology_exact_under(g,set_upair_commutative(pair.x,pair.y)));
    }
  }
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(sides[0],sides[1]),bool_implications_conjoin(sides[2],sides[3]));
  fol_fold_end(&labelFold);label_end(&scopes);return result;
}
static Theorem grid_vertex_points_distinct(void) {
  require_complex_theorem(topology_state,complex_challenge("cpx-pair-injective"));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  require_real_theorem(topology_state,real_challenge("real-le-transitive"));
  LabelScopes scopes;label_scopes(&scopes);
  Symbol next=require_next_coordinate(topology_state),lt=require_real_less(topology_state),to=require_to_real(topology_state),pair=require_complex_pair(topology_state),triples[]={boolean.P0,boolean.P1},v[2][3];
  Symbol g=label_statement("grid-vertex-points-distinct").x;Theorem given=logic_assume(g),axes[]={logic_and_left(given),logic_and_right(given)},different[2][3][3]={0};
  for(unsigned axis=0;axis<2;++axis){
    v[axis][0]=unary(boolean.P0,triples[axis]);v[axis][1]=unary(boolean.P0,unary(boolean.P1,triples[axis]));v[axis][2]=unary(boolean.P1,unary(boolean.P1,triples[axis]));
    Theorem orders[3];
    for(unsigned j=0;j<2;++j){
      Theorem fact=j?logic_and_right(axes[axis]):logic_and_left(axes[axis]);
      Theorem parts=fol_rewrite(fact,topology_opened(next,term(boolean.Pair,v[axis][j],v[axis][j+1]),unary(axis?boolean.P1:boolean.P0,Y)));
      orders[j]=logic_and_left(logic_and_right(logic_and_right(parts)));
    }
    orders[2]=topology_strict_weak(v[axis][0],v[axis][1],v[axis][2],orders[0],topology_strict_to_weak(v[axis][1],v[axis][2],orders[1]));
    for(unsigned i=0;i<3;++i)for(unsigned j=i+1;j<3;++j){
      Theorem order=orders[j-i==2?2:i];
      order=fol_rewrite_reverse(order,real_comparison_inputs_normalized(topology_state,lt,v[axis][i],v[axis][j]));
      Symbol a=unary(to,v[axis][i]),b=unary(to,v[axis][j]);
      different[axis][i][j]=topology_strict_unequal(a,b,order);
      different[axis][j][i]=fol_rewrite(different[axis][i][j],proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
    }
  }
  /* S,E,N,W,center. Separate on the first coordinate which differs. */
  const unsigned indices[5][2]={{1,0},{2,1},{1,2},{0,1},{1,1}};Symbol points[5];
  for(unsigned i=0;i<5;++i)points[i]=term(pair,v[0][indices[i][0]],v[1][indices[i][1]]);
  Theorem result=0;
  for(unsigned i=0;i<5;++i)for(unsigned j=i+1;j<5;++j){
    unsigned axis=indices[i][0]==indices[j][0];Symbol equality=eq_value(points[i],points[j]),h=term(boolean.And,g,equality);
    Theorem coordinates=complex_equation(topology_state,"cpx-pair-injective",term(boolean.Pair,v[0][indices[i][0]],v[1][indices[i][1]]),term(boolean.Pair,v[0][indices[j][0]],v[1][indices[j][1]]));
    Theorem both=fol_rewrite(logic_and_right(logic_assume(h)),coordinates),same=axis?logic_and_right(both):logic_and_left(both);
    Theorem impossible=logic_contradiction(same,logic_weaken(h,different[axis][indices[i][axis]][indices[j][axis]]),boolean.False);
    Theorem fact=topology_negate_after_contradiction(impossible);
    result=result?bool_implications_conjoin(result,fact):fact;
  }
  label_end(&scopes);return result;
}
static Theorem edge_endpoint_separator(void) {
  require_topology_theorem(topology_state,jordan_challenge("same-edge-endpoints"));
  LabelScopes scopes;label_scopes(&scopes);
  Symbol same=require_same_grid_edge(topology_state),g=label_statement("edge-endpoint-separator").x,h=term(boolean.And,g,term(same,boolean.P0,boolean.P1));
  Theorem endpoints=topology_implication("same-edge-endpoints",boolean.P0,boolean.P1,logic_and_right(logic_assume(h)));
  Theorem supplied=logic_and_left(logic_assume(h)),member=label_eq_rewrite(logic_and_left(supplied),topology_guarded_argument(sets.In,endpoints,Y,true));
  Theorem absent=logic_and_right(supplied);
  member=fol_align_conclusion(member,topology_application(get_thm(absent)->y,boolean.Not).x);
  Theorem result=topology_negate_after_contradiction(logic_contradiction(member,absent,boolean.False));
  label_end(&scopes);return result;
}
/* The finite direction split is kept here. All geometry and all six sector
 * transports are named prerequisites; each branch only instantiates them. */
typedef struct {
  Symbol guard,star,grid,walk,data,indices[2],edges[2],center,points[4],radial[4];
  Theorem coords,polygon,simple,bounds,incident[2],centerVertex,labels[4],different[5][5];
  Theorem choices[2],omittedMembership[4][4];
  Theorem labelAt[2][4],denied[2][4][4],centerMember[4],incomingVertex;
} LabelVertex;
static Theorem label_conjunct(Theorem fact,Symbol part) {
  return bool_implication_transitive(fact,logic_extract(get_thm(fact)->y,part));
}
static Theorem label_apply(Theorem implication,Theorem premise) {
  return logic_apply(implication,fol_align_conclusion(premise,topology_application(get_thm(implication)->y,boolean.Impl).x));
}
static Theorem label_endpoint_member(Symbol guard,Symbol edge,bool last) {
  Symbol a=unary(boolean.P0,edge),b=unary(boolean.P1,edge),value=last?b:a;
  Theorem reflex=topology_exact_under(guard,proof_refl(value));
  return fol_rewrite_reverse(logic_or_intro(reflex,eq_value(value,last?a:b),last),set_upair_membership(value,a,b));
}
static Theorem label_vertex_same(LabelVertex *v,unsigned edge,unsigned side,Symbol guard,Theorem neighbor) {
  Symbol same=require_same_grid_edge(topology_state);bool centerFirst=side==1 || side==2;
  Theorem center=logic_weaken(guard,v->incident[edge]);
  /* edge 0 is incoming, edge 1 outgoing; the canonical radial orientations
   * are S->center, center->E, center->N, W->center. */
  bool reverse=(edge!=0)!=centerFirst;
  Theorem endpoints=bool_implications_conjoin(edge?center:neighbor,edge?neighbor:center);
  Theorem opened=topology_opened(same,v->edges[edge],v->radial[side]);
  ThmBody alternatives=topology_application(get_thm(opened)->f,boolean.Or);
  endpoints=fol_align_conclusion(endpoints,reverse?alternatives.y:alternatives.x);
  return fol_rewrite_reverse(logic_or_intro(endpoints,reverse?alternatives.x:alternatives.y,reverse),opened);
}
static void label_vertex_prepare_directions(LabelVertex *v) {
  v->incomingVertex=topology_equal_chain(v->incident[0],v->centerVertex);
  for(unsigned side=0;side<4;++side){
    Symbol endpoints=set_upair(unary(boolean.P0,v->radial[side]),unary(boolean.P1,v->radial[side]));
    Theorem member=label_endpoint_member(v->guard,v->radial[side],side==0 || side==3);
    v->centerMember[side]=label_eq_rewrite(member,topology_guarded_argument(sets.In,v->centerVertex,endpoints,false));
    for(unsigned edge=0;edge<2;++edge){
      Symbol other=unary(edge?boolean.P1:boolean.P0,v->edges[edge]);
      Symbol g=term(boolean.And,v->guard,eq_value(other,v->points[side]));
      Theorem same=label_vertex_same(v,edge,side,g,logic_and_right(logic_assume(g)));
      v->labelAt[edge][side]=topology_implication("grid-edge-components-same",term(boolean.Pair,v->edges[edge],v->radial[side]),v->data,same);
      Theorem equal=topology_implication("same-edge-endpoints",v->edges[edge],v->radial[side],same);
      Theorem present=label_endpoint_member(g,v->radial[side],side==1 || side==2);
      present=label_eq_rewrite(present,topology_guarded_argument(sets.In,logic_eq_symmetry(equal),v->points[side],true));
      for(unsigned candidate=0;candidate<4;++candidate)if(candidate!=side)
        v->denied[edge][side][candidate]=topology_implication("edge-endpoint-separator",term(boolean.Pair,v->edges[edge],v->radial[candidate]),v->points[side],
          bool_implications_conjoin(present,logic_weaken(g,v->omittedMembership[side][candidate])));
    }
  }
}
static Theorem label_vertex_case(LabelVertex *v,unsigned first,unsigned second,Symbol guard) {
  unsigned selected[]={first,second};Theorem hypotheses[2],equal[2];
  Theorem common=logic_extract(guard,v->guard);
  for(unsigned k=0;k<2;++k){
    Theorem at=v->labelAt[k][selected[k]];
    Symbol direction=topology_application(get_thm(at)->x,boolean.And).y;
    hypotheses[k]=bool_implications_conjoin(common,logic_extract(guard,direction));
    equal[k]=bool_implication_transitive(hypotheses[k],at);
  }
  if(first==second)return topology_equal_chain(equal[0],logic_eq_symmetry(equal[1]));
  Theorem omissions[2];unsigned count=0;
  for(unsigned side=0;side<4;++side)if(side!=first && side!=second){
    Theorem denied=bool_implications_conjoin(bool_implication_transitive(hypotheses[0],v->denied[0][first][side]),bool_implication_transitive(hypotheses[1],v->denied[1][second][side]));
    Theorem incidence=bool_implications_conjoin(logic_weaken(guard,v->incomingVertex),logic_weaken(guard,v->centerMember[side]));
    Theorem condition=bool_implications_conjoin(logic_weaken(guard,v->simple),bool_implications_conjoin(logic_weaken(guard,v->bounds),bool_implications_conjoin(incidence,denied)));
    omissions[count++]=topology_implication("polygon-vertex-unused-edge",v->walk,term(boolean.Pair,term(boolean.Pair,v->indices[0],v->indices[1]),v->radial[side]),condition);
  }
  static const char *names[4][4]={
    {NULL,"grid-vertex-south-east-components","grid-vertex-south-north-components",NULL},
    {NULL,NULL,"grid-vertex-east-north-components","grid-vertex-east-west-components"},
    {NULL,NULL,NULL,"grid-vertex-north-west-components"},
    {"grid-vertex-west-south-components",NULL,NULL,NULL}};
  bool reverse=!names[first][second];const char *name=reverse?names[second][first]:names[first][second];
  Theorem transition=topology_implication(name,v->star,term(boolean.Pair,v->grid,v->walk),
    bool_implications_conjoin(logic_weaken(guard,v->coords),bool_implications_conjoin(logic_weaken(guard,v->polygon),bool_implications_conjoin(omissions[0],omissions[1]))));
  if(reverse)transition=logic_eq_symmetry(transition);
  Theorem radial=topology_equal_chain(logic_weaken(guard,v->labels[first]),topology_equal_chain(transition,logic_eq_symmetry(logic_weaken(guard,v->labels[second]))));
  return topology_equal_chain(equal[0],topology_equal_chain(radial,logic_eq_symmetry(equal[1])));
}
/* Direction order in grid-vertex-neighbors: (S or N) or (W or E). */
static Theorem label_vertex_split(LabelVertex *v,unsigned edge,unsigned depth,unsigned offset,Theorem cases,unsigned firstSide) {
  if(depth==2){
    const unsigned direction[]={0,2,3,1};unsigned side=direction[offset];
    Symbol guard=get_thm(cases)->x;
    if(!edge){
      Theorem next=logic_weaken(guard,v->choices[1]);
      return label_vertex_split(v,1,0,0,next,side);
    }
    return label_vertex_case(v,firstSide,side,guard);
  }
  ThmBody disjunction=topology_application(get_thm(cases)->y,boolean.Or);Symbol guard=get_thm(cases)->x,parts[]={disjunction.x,disjunction.y};Theorem branches[2];
  for(unsigned k=0;k<2;++k){
    Symbol h=term(boolean.And,guard,parts[k]);
    branches[k]=label_vertex_split(v,edge,depth+1,offset+k*(depth?1:2),logic_and_right(logic_assume(h)),firstSide);
  }
  return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem grid_vertex_label_transport(void) {
  const char *deps[]={"grid-vertex-neighbors","grid-vertex-labels","grid-vertex-points-distinct","grid-edge-components-same","edge-endpoint-separator","polygon-vertex-unused-edge","polygon-edge-first","grid-polygon-indexed-edges","grid-edge-symmetric",
    "grid-vertex-south-north-components","grid-vertex-east-west-components","grid-vertex-south-east-components","grid-vertex-east-north-components","grid-vertex-north-west-components","grid-vertex-west-south-components"};
  for(unsigned j=0;j<sizeof(deps)/sizeof(*deps);++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  LabelScopes scopes;label_scopes(&scopes);FolFold extra[6];
  Symbol edge=require_polygon_edge(topology_state),polygon=require_grid_polygon(topology_state),gridEdge=require_grid_edge(topology_state),label=require_grid_edge_components(topology_state),same=require_same_grid_edge(topology_state),omit=require_polygon_omits_edge(topology_state);
  Symbol ops[]={edge,polygon,gridEdge,label,same,omit};for(unsigned j=0;j<6;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(extra+j,ops[j]);}
  LabelVertex v={0};v.guard=label_statement("grid-vertex-label-transport").x;v.star=X;v.grid=unary(boolean.P0,Y);Symbol tail=unary(boolean.P1,Y),indices=unary(boolean.P1,tail);v.walk=unary(boolean.P0,tail);
  for(unsigned j=0;j<2;++j){v.indices[j]=unary(j?boolean.P1:boolean.P0,indices);v.edges[j]=term(edge,v.walk,v.indices[j]);}
  v.data=term(boolean.Pair,v.grid,unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),v.walk)));
  Symbol a=unary(boolean.P0,boolean.P0),b=unary(boolean.P0,unary(boolean.P1,boolean.P0)),c=unary(boolean.P1,unary(boolean.P1,boolean.P0));
  Symbol d=unary(boolean.P0,boolean.P1),e=unary(boolean.P0,unary(boolean.P1,boolean.P1)),f=unary(boolean.P1,unary(boolean.P1,boolean.P1)),pair=require_complex_pair(topology_state);
  v.center=term(pair,b,e);v.points[0]=term(pair,b,d);v.points[1]=term(pair,c,e);v.points[2]=term(pair,b,f);v.points[3]=term(pair,a,e);
  for(unsigned j=0;j<4;++j)v.radial[j]=j==1||j==2?term(boolean.Pair,v.center,v.points[j]):term(boolean.Pair,v.points[j],v.center);
  Theorem given=logic_assume(v.guard),rest=logic_and_right(given);v.coords=logic_and_left(given);v.polygon=logic_and_left(rest);rest=logic_and_right(rest);v.bounds=logic_and_left(rest);rest=logic_and_right(rest);v.incident[0]=logic_and_left(rest);v.incident[1]=logic_and_right(rest);
  v.simple=logic_and_left(fol_rewrite(v.polygon,topology_opened(polygon,v.walk,v.grid)));
  Symbol simpleOp=require_vertex_simple_walk(topology_state);
  Theorem walk=logic_and_left(fol_rewrite(v.simple,topology_opened(simpleOp,v.walk,v.walk)));
  Theorem natural=logic_and_left(fol_rewrite(walk,topology_walk_structure(v.walk)));
  v.centerVertex=topology_equal_chain(logic_eq_symmetry(v.incident[1]),logic_from_truth(v.guard,topology_truth("polygon-edge-first",v.walk,v.indices[1])));
  Theorem labels=topology_implication("grid-vertex-labels",X,v.data,v.coords);
  v.labels[0]=logic_and_left(logic_and_left(labels));v.labels[1]=logic_and_right(logic_and_left(labels));v.labels[2]=logic_and_left(logic_and_right(labels));v.labels[3]=logic_and_right(logic_and_right(labels));
  Theorem different=topology_implication("grid-vertex-points-distinct",X,v.grid,v.coords);Symbol points[]={v.points[0],v.points[1],v.points[2],v.points[3],v.center};
  for(unsigned i=0;i<5;++i)for(unsigned j=i+1;j<5;++j){
    v.different[i][j]=label_conjunct(different,unary(boolean.Not,eq_value(points[i],points[j])));
    v.different[j][i]=fol_rewrite(v.different[i][j],proof_diagonal_congruence(boolean.Not,eq_symmetric_values(points[i],points[j])));
  }
  for(unsigned i=0;i<4;++i)for(unsigned j=0;j<4;++j)if(i!=j){
    unsigned left=j==1||j==2?4:j,right=left==4?j:4;
    Theorem absent=fol_rewrite_reverse(bool_implications_conjoin(v.different[i][left],v.different[i][right]),bool_not_or(eq_value(points[i],points[left]),eq_value(points[i],points[right])));
    v.omittedMembership[i][j]=fol_rewrite_reverse(absent,proof_diagonal_congruence(boolean.Not,set_upair_membership(points[i],points[left],points[right])));
  }
  Theorem every=topology_implication("grid-polygon-indexed-edges",v.walk,v.grid,v.polygon);
  for(unsigned j=0;j<2;++j){
    Theorem bound=j?logic_and_right(v.bounds):logic_and_left(v.bounds);
    Theorem natDomain=logic_eq_symmetry(topology_walk_next_as_successor(topology_walk_count(v.walk),natural));
    bound=label_eq_rewrite(bound,topology_guarded_argument(sets.In,natDomain,v.indices[j],true));
    Theorem typed=label_apply(fol_all_eliminate(every,v.indices[j]),bound);
    Symbol other=unary(j?boolean.P1:boolean.P0,v.edges[j]),oriented=j?v.edges[j]:term(boolean.Pair,unary(boolean.P1,v.edges[j]),other);
    if(!j)typed=topology_implication("grid-edge-symmetric",v.edges[j],v.grid,typed);
    typed=fol_align_conclusion(typed,term(gridEdge,oriented,v.grid));
    Theorem opened=topology_opened(gridEdge,oriented,v.grid),record=topology_opened(gridEdge,term(boolean.Pair,unary(j?boolean.P0:boolean.P1,v.edges[j]),other),v.grid);
    typed=fol_rewrite_reverse(fol_rewrite(typed,opened),record);
    Theorem change=topology_guarded_argument(gridEdge,topology_guarded_argument(boolean.Pair,v.incident[j],other,false),v.grid,false);
    typed=label_eq_rewrite(typed,change);
    v.choices[j]=topology_implication("grid-vertex-neighbors",X,term(boolean.Pair,v.grid,other),bool_implications_conjoin(v.coords,typed));
  }
  label_vertex_prepare_directions(&v);
  Theorem result=label_vertex_split(&v,0,0,0,v.choices[0],0);
  for(int j=5;j>=0;--j)fol_fold_end(extra+j);
  label_end(&scopes);return result;
}
/* Framing supplies a star at a vertex. The same interface is used for the
 * adjacent-label step and for the existence of an initial two-component label. */
typedef struct {
  Symbol guard,grid,box,n,domain,data;
  Theorem polygon,frame,contained,walk,natural,everyEdge;
} FramedLabels;
static Theorem framed_label_edge(FramedLabels *f,Symbol i,Theorem bound) {
  Symbol g=get_thm(bound)->x;
  Theorem normalized=logic_eq_symmetry(topology_walk_next_as_successor(f->n,logic_weaken(g,f->natural)));
  bound=label_eq_rewrite(bound,topology_guarded_argument(sets.In,normalized,i,true));
  return label_apply(fol_all_eliminate(logic_weaken(g,f->everyEdge),i),bound);
}
static Theorem framed_label_star(FramedLabels *f,Symbol i,Theorem bound) {
  Symbol g=get_thm(bound)->x,edge=term(require_polygon_edge(topology_state),X,i),vertex=term(require_graph_apply(topology_state),X,i);
  Theorem typed=framed_label_edge(f,i,bound),vertices=topology_implication("grid-edge-vertices",edge,f->grid,typed);
  Theorem first=logic_from_truth(g,topology_truth("polygon-edge-first",X,i));
  Theorem onGrid=label_eq_rewrite(logic_and_left(vertices),topology_guarded_argument(require_grid_vertex(topology_state),first,f->grid,false));
  Theorem inWalk=topology_implication("walk-vertex-in-trace",X,i,bool_implications_conjoin(logic_weaken(g,f->walk),bound));
  Symbol walkTrace=unary(require_walk_trace(topology_state),X),close=term(require_axis_trace(topology_state),unary(require_walk_end(topology_state),X),unary(require_walk_start(topology_state),X));
  Theorem inTrace=fol_rewrite_reverse(logic_or_intro(inWalk,set_in(vertex,close),false),set_union2_membership(vertex,walkTrace,close));
  Theorem traceDefinition=topology_opened(require_polygon_trace(topology_state),X,X);
  inTrace=fol_rewrite_reverse(inTrace,proof_congruence(sets.In,proof_refl(vertex),traceDefinition));
  Symbol trace=unary(require_polygon_trace(topology_state),X),box=term(require_open_rectangle(topology_state),unary(boolean.P0,f->box),unary(boolean.P1,f->box));
  Theorem enclosed=fol_align_conclusion(logic_weaken(g,f->contained),set_subset(trace,box));
  Theorem interior=topology_subset_member(vertex,trace,box,enclosed,fol_align_conclusion(inTrace,set_in(vertex,trace)));
  return topology_implication("framed-grid-vertex-neighborhood",term(boolean.Pair,f->box,vertex),f->grid,
    bool_implications_conjoin(logic_weaken(g,f->frame),bool_implications_conjoin(onGrid,interior)));
}
static Theorem framed_label_step(FramedLabels *f,Symbol i,Theorem member) {
  Symbol g=get_thm(member)->x,next=require_natural_successor(topology_state),k=unary(next,i),edgeOp=require_polygon_edge(topology_state),apply=require_graph_apply(topology_state);
  Theorem natural=logic_weaken(g,f->natural),firstBound,nextBound;topology_finite_index_bounds(f->n,i,natural,member,&firstBound,&nextBound);
  firstBound=fol_align_conclusion(firstBound,set_in(i,f->domain));nextBound=fol_align_conclusion(nextBound,set_in(k,f->domain));
  Theorem star=framed_label_star(f,k,nextBound);Symbol witness=fol_witness(get_thm(star)->y,true);
  Theorem parts=fol_exists_eliminate(star),coords=logic_and_left(parts),center=logic_and_right(parts);
  Theorem inNormalized=label_eq_rewrite(member,topology_guarded_argument(sets.In,logic_eq_symmetry(topology_walk_fixed_natural(f->n,natural)),i,true));
  Theorem edge=topology_implication("polygon-edge-step",X,i,inNormalized);
  Theorem incoming=fol_object_congruence(edge,unary(boolean.P1,context.Bvar0));
  incoming=fol_align_conclusion(incoming,eq_value(unary(boolean.P1,term(edgeOp,X,i)),term(apply,X,k)));
  incoming=topology_equal_chain(incoming,center);
  Theorem outgoing=topology_equal_chain(logic_from_truth(g,topology_truth("polygon-edge-first",X,k)),center);
  Theorem condition=bool_implications_conjoin(coords,bool_implications_conjoin(logic_weaken(g,f->polygon),
    bool_implications_conjoin(bool_implications_conjoin(firstBound,nextBound),bool_implications_conjoin(incoming,outgoing))));
  return topology_implication("grid-vertex-label-transport",witness,term(boolean.Pair,f->grid,term(boolean.Pair,X,term(boolean.Pair,i,k))),condition);
}
static Theorem framed_initial_split(LabelVertex *v,Symbol existential,unsigned depth,unsigned offset,Theorem cases) {
  Symbol g=get_thm(cases)->x;
  if(depth==2){
    const unsigned direction[]={0,2,3,1};unsigned side=direction[offset];
    Theorem same=label_vertex_same(v,1,side,g,cases);
    Theorem label=topology_implication("grid-edge-components-same",term(boolean.Pair,v->edges[1],v->radial[side]),v->data,same);
    label=topology_equal_chain(label,logic_weaken(g,v->labels[side]));
    Symbol rhs=topology_application(get_thm(label)->y,equality_axioms.Eq).y;ThmBody pair=topology_application(rhs,sets.Upair);
    return fol_exists_intro(existential,term(boolean.Pair,pair.x,pair.y),label);
  }
  ThmBody disjunction=topology_application(get_thm(cases)->y,boolean.Or);Symbol parts[]={disjunction.x,disjunction.y};Theorem branches[2];
  for(unsigned k=0;k<2;++k){Symbol h=term(boolean.And,g,parts[k]);branches[k]=framed_initial_split(v,existential,depth+1,offset+k*(depth?1:2),logic_and_right(logic_assume(h)));}
  return logic_or_cases(cases,branches[0],branches[1]);
}
static Theorem framed_initial_pair(FramedLabels *f,Theorem zero) {
  Theorem star=framed_label_star(f,boolean.False,zero);Symbol witness=fol_witness(get_thm(star)->y,true);Theorem parts=fol_exists_eliminate(star);
  LabelVertex v={0};v.guard=f->guard;v.star=witness;v.grid=f->grid;v.data=f->data;v.coords=logic_and_left(parts);
  v.edges[1]=term(require_polygon_edge(topology_state),X,boolean.False);
  v.incident[1]=topology_equal_chain(logic_from_truth(f->guard,topology_truth("polygon-edge-first",X,boolean.False)),logic_and_right(parts));
  Symbol ht=unary(boolean.P0,witness),vt=unary(boolean.P1,witness);
  Symbol a=unary(boolean.P0,ht),b=unary(boolean.P0,unary(boolean.P1,ht)),c=unary(boolean.P1,unary(boolean.P1,ht));
  Symbol d=unary(boolean.P0,vt),e=unary(boolean.P0,unary(boolean.P1,vt)),ff=unary(boolean.P1,unary(boolean.P1,vt)),pair=require_complex_pair(topology_state);
  v.center=term(pair,b,e);v.points[0]=term(pair,b,d);v.points[1]=term(pair,c,e);v.points[2]=term(pair,b,ff);v.points[3]=term(pair,a,e);
  for(unsigned j=0;j<4;++j)v.radial[j]=j==1||j==2?term(boolean.Pair,v.center,v.points[j]):term(boolean.Pair,v.points[j],v.center);
  Theorem labels=topology_implication("grid-vertex-labels",witness,f->data,v.coords);
  v.labels[0]=logic_and_left(logic_and_left(labels));v.labels[1]=logic_and_right(logic_and_left(labels));v.labels[2]=logic_and_left(logic_and_right(labels));v.labels[3]=logic_and_right(logic_and_right(labels));
  Symbol gridEdge=require_grid_edge(topology_state),other=unary(boolean.P1,v.edges[1]),record=term(boolean.Pair,unary(boolean.P0,v.edges[1]),other);
  Theorem typed=framed_label_edge(f,boolean.False,zero);
  typed=fol_rewrite_reverse(fol_rewrite(typed,topology_opened(gridEdge,v.edges[1],f->grid)),topology_opened(gridEdge,record,f->grid));
  typed=label_eq_rewrite(typed,topology_guarded_argument(gridEdge,topology_guarded_argument(boolean.Pair,v.incident[1],other,false),f->grid,false));
  Theorem choices=topology_implication("grid-vertex-neighbors",witness,term(boolean.Pair,f->grid,other),bool_implications_conjoin(v.coords,typed));
  Symbol first=term(require_grid_edge_components(topology_state),v.edges[1],f->data);
  Symbol body=eq_value(ctx_lift(first),set_upair(unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
  Symbol existential=unary(quantifiers.Exists,body);
  return framed_initial_split(&v,existential,0,0,choices);
}
static Theorem framed_grid_common_boundary_pair(void) {
  const char *deps[]={"grid-vertex-label-transport","framed-grid-vertex-neighborhood","walk-vertex-in-trace","grid-edge-vertices","polygon-edge-step","finite-sequence-constant-at"};
  for(unsigned j=0;j<sizeof(deps)/sizeof(*deps);++j)require_topology_theorem(topology_state,jordan_challenge(deps[j]));
  require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  (void)fun_graph_value(topology_state,X,Y,X);
  LabelScopes scopes;label_scopes(&scopes);FolFold extra[15],graphFold;
  Symbol label=require_grid_edge_components(topology_state),edge=require_polygon_edge(topology_state),polygon=require_grid_polygon(topology_state),succ=require_successor(topology_state),next=require_natural_successor(topology_state),apply=require_graph_apply(topology_state),graphOp=require_function_graph(topology_state);
  Symbol ops[]={label,edge,polygon,succ,next,apply,require_natural(topology_state),require_to_nat(topology_state),require_grid_edge(topology_state),require_grid_vertex(topology_state),require_polygon_trace(topology_state),require_walk_trace(topology_state),require_rectilinear_walk(topology_state),require_open_rectangle(topology_state),require_same_grid_edge(topology_state)};
  for(unsigned j=0;j<15;++j){proof_recipes_add_constructor(ops[j]);fol_fold_begin(extra+j,ops[j]);}
  fol_fold_binder_begin(&graphFold,graphOp,2);
  ThmBody statement=label_statement("framed-grid-common-boundary-pair");FramedLabels f={0};f.guard=statement.x;f.grid=unary(boolean.P0,Y);f.box=unary(boolean.P1,Y);f.n=topology_walk_count(X);f.domain=unary(succ,f.n);
  f.data=term(boolean.Pair,f.grid,unary(require_plane_complement(topology_state),unary(require_polygon_trace(topology_state),X)));
  Theorem given=logic_assume(f.guard),rest=logic_and_right(given);f.polygon=logic_and_left(given);f.frame=logic_and_left(rest);f.contained=logic_and_right(rest);
  Theorem simple=logic_and_left(fol_rewrite(f.polygon,topology_opened(polygon,X,f.grid)));f.natural=topology_polygon_natural(simple);
  f.walk=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X)));
  f.everyEdge=topology_implication("grid-polygon-indexed-edges",X,f.grid,f.polygon);
  proof_profile_enter("boundary pair: finite label graph");
  Symbol body=term(label,term(edge,ctx_lift(X),context.Bvar0),ctx_lift(f.data)),graph=term(graphOp,f.domain,body);
  Theorem schema=topology_truth("finite-sequence-constant-at",term(boolean.Pair,f.n,graph),Y);
  ThmBody schemaRule=topology_application(get_thm(schema)->f,boolean.Impl),premise=topology_application(schemaRule.x,boolean.And),base=topology_application(premise.x,boolean.And);
  Symbol all=base.y,i=fol_witness(all,false);ThmBody at=topology_application(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,f.guard,at.x),k=unary(next,i);Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(i,f.n));
  Theorem local=framed_label_step(&f,i,member),oldBound,nextBound;topology_finite_index_bounds(f.n,i,logic_weaken(h,f.natural),member,&oldBound,&nextBound);
  Theorem left=topology_finite_label_value(f.domain,body,i,fol_align_conclusion(oldBound,set_in(i,f.domain)));
  Theorem right=topology_finite_label_value(f.domain,body,k,fol_align_conclusion(nextBound,set_in(k,f.domain)));
  Theorem step=topology_equal_chain(left,topology_equal_chain(local,logic_eq_symmetry(right)));
  Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion(step,at.y)));
  proof_profile_leave();proof_profile_enter("boundary pair: initial pair");
  Theorem zero=topology_natural_zero_successor(f.n,f.natural),pairExists=framed_initial_pair(&f,zero);
  Symbol pairWitness=fol_witness(get_thm(pairExists)->y,true);Theorem initial=fol_exists_eliminate(pairExists);
  proof_profile_leave();proof_profile_enter("boundary pair: all edges including closing index");
  Symbol targetAll=get_thm(fol_evaluate(pairWitness,fol_body(statement.y,true)))->f,j=fol_witness(targetAll,false);
  ThmBody targetAt=topology_application(get_thm(fol_evaluate(j,fol_body(targetAll,false)))->f,boolean.Impl);Symbol q=term(boolean.And,f.guard,targetAt.x);
  Theorem bound=fol_align_conclusion(logic_and_right(logic_assume(q)),set_in(j,f.domain));
  Theorem constant=topology_implication("finite-sequence-constant-at",term(boolean.Pair,f.n,graph),j,
    bool_implications_conjoin(bool_implications_conjoin(logic_weaken(q,f.natural),logic_weaken(q,every)),bound));
  Theorem firstValue=topology_finite_label_value(f.domain,body,boolean.False,logic_weaken(q,zero)),value=topology_finite_label_value(f.domain,body,j,bound);
  Theorem labelEqualsFirst=topology_equal_chain(logic_eq_symmetry(value),topology_equal_chain(logic_eq_symmetry(constant),firstValue));
  Theorem answer=topology_equal_chain(labelEqualsFirst,logic_weaken(q,initial));
  Theorem universal=fol_all_intro(targetAll,logic_curry(fol_align_conclusion(answer,targetAt.y)));
  Theorem result=fol_exists_intro(statement.y,pairWitness,universal);
  proof_profile_leave();fol_fold_end(&graphFold);for(int j=14;j>=0;--j)fol_fold_end(extra+j);
  label_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_point_label_closure,(void),()) {
  const char *deps[]={"grid-cells-membership","grid-cell-point-member","grid-cell-polygon-component","grid-cell-closed-closure","closure-monotone"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  LabelScopes scopes;label_scopes(&scopes);FolFold extra[5];Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_plane_closure(topology_state),require_open_rectangle(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  ThmBody law=label_statement("grid-point-label-closure");Symbol g=law.x,grid=unary(boolean.P0,Y),p=unary(boolean.P0,unary(boolean.P1,Y)),k=unary(boolean.P1,unary(boolean.P1,Y)),ambient=unary(ops[2],unary(ops[1],X));
  Theorem given=logic_assume(g),def=topology_opened(require_grid_point_components(topology_state),p,term(boolean.Pair,grid,ambient));ThmBody image=topology_application(get_thm(def)->f,sets.Image),select=topology_application(image.x,require_select(topology_state));
  Theorem ex=fol_rewrite(fol_rewrite(logic_and_right(given),proof_congruence(sets.In,proof_refl(k),def)),set_image_membership(k,image.x,image.y));
  Symbol c=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),choice=fol_rewrite(logic_and_left(parts),label_select_membership(c,select.x,select.y)),same=logic_and_right(parts);
  Theorem cell=logic_and_right(fol_rewrite(logic_and_left(choice),topology_exact_truth(topology_truth("grid-cells-membership",grid,c))));
  Symbol a=unary(boolean.P0,c),b=unary(boolean.P1,c),inside=term(ops[4],a,b),closed=term(require_closed_rectangle(topology_state),a,b),point=unary(require_grid_cell_point(topology_state),c),component=term(require_path_component(topology_state),point,ambient);
  Theorem rep=topology_implication("grid-cell-point-member",c,grid,cell);
  Theorem subset=topology_implication("grid-cell-polygon-component",term(boolean.Pair,c,X),term(boolean.Pair,grid,point),bool_implications_conjoin(bool_implications_conjoin(cell,logic_and_left(given)),rep));
  Theorem closedSubset=topology_implication("grid-cell-closed-closure",c,grid,cell);
  Theorem member=topology_subset_member(p,closed,unary(ops[3],inside),closedSubset,logic_and_right(choice));
  Theorem monotone=topology_implication("closure-monotone",inside,component,subset);
  member=topology_subset_member(p,unary(ops[3],inside),unary(ops[3],component),monotone,member);
  Theorem change=fol_predicate_congruence(logic_eq_symmetry(same),set_in(ctx_lift(p),unary(ops[3],context.Bvar0)));
  Theorem result=fol_eq_rewrite_bounded(member,change,NULL);
  for(int i=4;i>=0;--i)fol_fold_end(extra+i);
  label_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_edge_component_closure,(void),()) {
  topology_polygon_frame_prepare();
  const char *deps[]={"framed-grid-boundary-components","grid-point-label-closure"};for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  LabelScopes scopes;label_scopes(&scopes);FolFold extra[5];Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_grid_edge_components(topology_state),require_polygon_edge(topology_state)};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  ThmBody law=label_statement("polygon-edge-component-closure");Symbol g=law.x,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),i=unary(boolean.P0,data),z=unary(boolean.P1,data),ambient=unary(ops[2],unary(ops[1],X));
  Theorem given=logic_assume(g),rest=logic_and_right(given);PolygonFrameView frame=topology_polygon_frame_view(X,grid,logic_and_left(given));
  Theorem premise=bool_implications_conjoin(frame.polygon,bool_implications_conjoin(frame.frame,bool_implications_conjoin(frame.enclosed,frame.nested)));
  Theorem ex=topology_implication("framed-grid-boundary-components",X,term(boolean.Pair,frame.grid,term(boolean.Pair,frame.outer,frame.inner)),premise);
  Theorem parts=logic_and_right(fol_exists_eliminate(ex));
  Theorem label=fol_apply_bounded(fol_all_eliminate(logic_and_left(parts),i),logic_and_left(rest),NULL);
  Theorem covered=fol_apply_bounded(fol_all_eliminate(logic_and_right(parts),z),logic_and_right(rest),NULL);
  Symbol component=term(require_path_component(topology_state),z,ambient),edge=term(ops[4],X,i),mid=unary(require_edge_midpoint(topology_state),edge),labelData=term(boolean.Pair,frame.grid,ambient);
  covered=fol_eq_rewrite_bounded(covered,topology_guarded_argument(sets.In,logic_eq_symmetry(label),component,true),NULL);
  covered=fol_rewrite(covered,proof_congruence(sets.In,proof_refl(component),topology_opened(ops[3],edge,labelData)));
  Theorem result=topology_implication("grid-point-label-closure",X,term(boolean.Pair,frame.grid,term(boolean.Pair,mid,component)),bool_implications_conjoin(frame.polygon,covered));
  for(int j=4;j>=0;--j)fol_fold_end(extra+j);
  label_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_component_trap,(void),()) {
  const char *deps[]={"polygon-edge-component-closure","grid-polygon-complement-open","path-component-path-connected","closure-component","path-component-equal"};
  for(unsigned i=0;i<5;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  LabelScopes scopes;label_scopes(&scopes);FolFold extra[8];Symbol ops[]={require_grid_polygon(topology_state),require_polygon_trace(topology_state),require_plane_complement(topology_state),require_polygon_edge(topology_state),require_edge_midpoint(topology_state),require_plane_open(topology_state),require_path_connected(topology_state),require_path_joined(topology_state)};
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(extra+i,ops[i]);}
  ThmBody law=label_statement("polygon-component-trap");Symbol g=law.x,grid=unary(boolean.P0,Y),data=unary(boolean.P1,Y),points=unary(boolean.P0,data),q=unary(boolean.P0,points),z=unary(boolean.P1,points),i=unary(boolean.P1,data),w=boolean.P0,v=boolean.P1;
  Symbol a=unary(ops[2],unary(ops[1],w)),b=unary(ops[2],unary(ops[1],v)),component=require_path_component(topology_state),u=term(component,q,a),p=unary(ops[4],term(ops[3],w,i));
  Theorem given=logic_assume(g),polygons=logic_and_left(given),rest=logic_and_right(given),qm=logic_and_left(rest),tail=logic_and_right(rest),index=logic_and_left(tail),last=logic_and_right(tail),subset=logic_and_left(last),hit=logic_and_right(last);
  proof_profile_enter("theta trap: boundary adherence");
  Theorem closure=topology_implication("polygon-edge-component-closure",w,term(boolean.Pair,grid,term(boolean.Pair,i,q)),bool_implications_conjoin(logic_and_left(polygons),bool_implications_conjoin(index,qm)));
  proof_profile_leave();proof_profile_enter("theta trap: component topology");
  Theorem openA=topology_implication("grid-polygon-complement-open",w,grid,logic_and_left(polygons)),openB=topology_implication("grid-polygon-complement-open",v,grid,logic_and_right(polygons));
  Theorem typed=logic_and_left(fol_rewrite(openA,topology_opened(ops[5],a,a)));
  Theorem connected=topology_implication("path-component-path-connected",q,a,typed);
  Theorem membership=fol_rewrite(hit,topology_component_member(p,z,b));
  proof_profile_leave();proof_profile_enter("theta trap: closure transfer");
  Theorem trapped=topology_implication("closure-component",term(boolean.Pair,p,u),b,bool_implications_conjoin(openB,bool_implications_conjoin(connected,bool_implications_conjoin(subset,bool_implications_conjoin(logic_and_left(membership),closure)))));
  Theorem same=topology_implication("path-component-equal",term(boolean.Pair,z,p),b,logic_and_right(membership));
  Theorem result=fol_eq_rewrite_bounded(trapped,topology_guarded_argument(sets.Subset,logic_eq_symmetry(same),u,true),NULL);
  proof_profile_leave();for(int j=7;j>=0;--j)fol_fold_end(extra+j);
  label_end(&scopes);return result;
}
TopologyDerivation topology_edge_labels_derivation(const char *name) {
  if(!strcmp(name,"grid-edge-midpoint-interior"))return grid_edge_midpoint_interior;
  if(!strcmp(name,"polygon-component-trap"))return polygon_component_trap;
  if(!strcmp(name,"grid-point-label-closure"))return grid_point_label_closure;
  if(!strcmp(name,"polygon-edge-component-closure"))return polygon_edge_component_closure;
  if(!strcmp(name,"framed-grid-common-boundary-pair"))return framed_grid_common_boundary_pair;
  if(!strcmp(name,"grid-vertex-label-transport"))return grid_vertex_label_transport;
  if(!strcmp(name,"grid-vertex-points-distinct"))return grid_vertex_points_distinct;
  if(!strcmp(name,"edge-endpoint-separator"))return edge_endpoint_separator;
  if(!strcmp(name,"grid-vertex-labels"))return grid_vertex_labels;
  if(!strcmp(name,"grid-edge-components-same"))return grid_edge_components_same;
  if(!strcmp(name,"axis-edge-midpoint"))return axis_edge_midpoint;
  if(!strcmp(name,"vertical-edge-components"))return vertical_edge_components;
  if(!strcmp(name,"horizontal-edge-components"))return horizontal_edge_components;
  if(!strcmp(name,"grid-edge-components-reverse"))return grid_edge_components_reverse;
  if(!strcmp(name,"real-midpoint-diagonal"))return real_midpoint_diagonal;
  if(!strcmp(name,"real-midpoint-bounds"))return real_midpoint_bounds;
  if(!strcmp(name,"edge-midpoint-reverse"))return edge_midpoint_reverse;
  if(!strcmp(name,"vertical-edge-point-components"))return vertical_edge_point_components;
  if(!strcmp(name,"horizontal-edge-point-components"))return horizontal_edge_point_components;
  return NULL;
}
