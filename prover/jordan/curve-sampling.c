#include "prover/topology/internal.h"
#include "definitions/jordan/curve-sampling.h"
#include "definitions/jordan/subdivision.h"
#include "definitions/jordan/chain.h"
#include "definitions/jordan/two-connected.h"
typedef struct {FolFold base[12],extra[11];} CGScopes;
static void cg_begin(CGScopes *s) {
  topology_uniform_scopes(s->base);
  FolOperator ops[]={{require_curve_sample_count(topology_state),0,2},{require_curve_sample_blocks(topology_state),0,2},{require_curve_grid_family(topology_state),0,2},{require_subdivision_point(topology_state),0,2},{require_sample_grid_block(topology_state),0,2},{require_sample_grid_admissible(topology_state),0,2},{require_curve_image(topology_state),0,1},{require_natural(topology_state),0,1},{require_successor(topology_state),0,1},{require_real_inv(topology_state),0,1},{require_real_interval(topology_state),0,2}};
  fol_operators_begin(s->extra,11,ops);
}
static void cg_end(CGScopes *s) {fol_operators_end(s->extra,11);topology_uniform_end(s->base);}
static ThmBody cg_law(const char *name) {
  Symbol c=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl);
}
static Theorem curve_sample_count_control(void) {
  const char *deps[]={"continuous-curve-uniform","uniform-subdivision-control"};
  for(unsigned i=0;i<2;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CGScopes scopes;cg_begin(&scopes);ThmBody law=cg_law("curve-sample-count-control");Symbol g=law.x;
  Theorem given=logic_assume(g),uniform=topology_implication("continuous-curve-uniform",X,X,logic_and_left(given));
  Theorem ex=topology_implication("uniform-subdivision-control",term(boolean.Pair,X,require_real_unit_interval(topology_state)),term(boolean.Pair,Y,boolean.True),bool_implications_conjoin(uniform,logic_and_right(given)));
  Symbol n=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex);
  Theorem properties=bool_implications_conjoin(logic_and_left(chosen),bool_implications_conjoin(logic_and_left(logic_and_right(chosen)),logic_and_right(logic_and_right(logic_and_right(chosen)))));
  Theorem def=topology_opened(require_curve_sample_count(topology_state),X,Y);ThmBody choice=topology_application(get_thm(def)->f,quantifiers.Choice);
  Theorem selected=fol_exists_eliminate(fol_exists_intro(quant_exists(choice.x),n,properties));
  Theorem change=fol_predicate_congruence(topology_exact_under(g,proof_symm(def)),choice.x);
  selected=fol_eq_rewrite_bounded(selected,change,NULL);
  Theorem result=topology_matched(selected,law.y);cg_end(&scopes);return result;
}
static Symbol cg_point(Symbol f,Symbol n,Symbol i) {
  return term(require_graph_apply(topology_state),f,term(require_subdivision_point(topology_state),i,n));
}
static Theorem cg_image_member(Symbol f,Symbol t,Theorem inUnit) {
  Symbol g=get_thm(inUnit)->x,value=term(require_graph_apply(topology_state),f,t),unit=require_real_unit_interval(topology_state),body=term(require_graph_apply(topology_state),ctx_lift(f),context.Bvar0);
  Theorem member=set_image_membership(value,unit,body);
  Theorem source=fol_exists_intro(get_thm(member)->f,t,bool_implications_conjoin(inUnit,logic_from_truth(g,proof_equation(eq_reflexive(value)))));
  source=fol_rewrite_reverse(source,member);
  return fol_rewrite_reverse(source,proof_congruence(sets.In,proof_refl(value),topology_opened(require_curve_image(topology_state),f,f)));
}
static Theorem cg_admissible(Symbol f,Symbol n,Symbol i,Symbol env,Theorem index,Theorem natural,Theorem positiveCount,Theorem mesh,Theorem range) {
  Symbol t=term(require_subdivision_point(topology_state),i,n),p=cg_point(f,n,i),box=term(require_closed_rectangle(topology_state),unary(boolean.P0,unary(boolean.P0,env)),unary(boolean.P1,unary(boolean.P0,env)));
  Theorem inUnit=topology_implication("subdivision-index-bounds",n,i,bool_implications_conjoin(bool_implications_conjoin(natural,positiveCount),index));
  Theorem member=topology_subset_member(p,unary(require_curve_image(topology_state),f),box,range,cg_image_member(f,t,inUnit));
  Theorem result=bool_implications_conjoin(logic_and_left(mesh),bool_implications_conjoin(logic_and_right(mesh),member));
  return fol_rewrite_reverse(result,topology_opened(require_sample_grid_admissible(topology_state),p,env));
}
static Theorem cg_label(Symbol f,Symbol env,Symbol i,Theorem index) {
  Theorem graph=topology_opened(require_curve_sample_blocks(topology_state),f,env);
  ThmBody data=topology_application(get_thm(graph)->f,require_function_graph(topology_state));
  Theorem value=topology_finite_label_value(data.x,data.y,i,index);
  return topology_equal_chain(topology_exact_under(get_thm(index)->x,proof_congruence(require_graph_apply(topology_state),graph,proof_refl(i))),value);
}
static Theorem continuous_sampled_grid_connected(void) {
  const char *deps[]={"curve-sample-count-control","subdivision-index-bounds","subdivision-cell-geometry","sample-grid-block","sample-grid-overlap","grid-chain-connected","subdivision-order"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  const char *setdeps[]={"nat-member","nat-successor","ordinal-successor-comparison","successor-membership"};
  for(unsigned i=0;i<4;++i)require_set_theory_theorem(topology_state,set_theory_challenge(setdeps[i]));
  (void)fun_graph_value(topology_state,X,Y,X);real_one_positive(topology_state);
  CGScopes scopes;cg_begin(&scopes);FolFold extra[8];
  FolOperator ops[]={{require_function_graph(topology_state),2,2},{require_grid_two_connected(topology_state),0,2},{require_finite_family_union(topology_state),0,2},{require_closed_rectangle(topology_state),0,2},{require_sample_grid_frames(topology_state),0,2},{require_uniform_block_grid(topology_state),0,1},{require_intersection(topology_state),0,2},{require_natural_successor(topology_state),0,1}};fol_operators_begin(extra,8,ops);
  ThmBody law=cg_law("continuous-sampled-grid-connected");Symbol g=law.x,h=unary(boolean.P1,Y),n=term(require_curve_sample_count(topology_state),X,h),f=term(require_curve_sample_blocks(topology_state),X,Y),grid=unary(require_uniform_block_grid(topology_state),term(require_sample_grid_frames(topology_state),unary(boolean.P0,Y),h)),succ=require_successor(topology_state),next=require_natural_successor(topology_state),conn=require_grid_two_connected(topology_state),domain=unary(succ,n);
  Theorem given=logic_assume(g),mesh=logic_and_left(logic_and_right(given)),range=logic_and_right(logic_and_right(given));
  Theorem control=topology_implication("curve-sample-count-control",X,h,bool_implications_conjoin(logic_and_left(given),mesh)),nn=logic_and_left(control),large=logic_and_left(logic_and_right(control)),pairs=logic_and_right(logic_and_right(control));
  Theorem pn=topology_strict_weak(boolean.False,boolean.True,n,logic_from_truth(g,real_one_positive(topology_state)),topology_strict_to_weak(boolean.True,n,large));
  Symbol c=definition_require(topology_state,&jordan_challenge("grid-chain-connected")->recipe);
  ThmBody chain=topology_application(get_thm(topology_opened(c,term(boolean.Pair,n,f),grid))->f,boolean.Impl),tail=topology_application(topology_application(chain.x,boolean.And).y,boolean.And);
  Symbol all=tail.x,i=fol_witness(all,false),local=term(boolean.And,g,set_in(i,domain));
  Theorem index=logic_and_right(logic_assume(local));
  Theorem admissible=cg_admissible(X,n,i,Y,index,logic_weaken(local,nn),logic_weaken(local,pn),logic_weaken(local,mesh),logic_weaken(local,range));
  Theorem connected=logic_and_left(topology_implication("sample-grid-block",cg_point(X,n,i),Y,admissible));
  Theorem label=cg_label(X,Y,i,index);
  connected=fol_eq_rewrite_bounded(connected,topology_guarded_argument(conn,logic_eq_symmetry(label),grid,false),NULL);
  Theorem each=fol_all_intro(all,logic_curry(connected));
  all=tail.y;i=fol_witness(all,false);local=term(boolean.And,g,set_in(i,n));
  Theorem inN=logic_and_right(logic_assume(local)),ni=topology_walk_set_apply("nat-member",n,i,bool_implications_conjoin(logic_weaken(local,nn),inN)),ib,jb;
  topology_finite_index_bounds(n,i,logic_weaken(local,nn),inN,&ib,&jb);
  Symbol j=unary(next,i),si=unary(succ,i),a=term(require_subdivision_point(topology_state),i,n),b=term(require_subdivision_point(topology_state),si,n),cell=term(require_real_interval(topology_state),a,b);
  Theorem nextEq=topology_walk_next_as_successor(i,ni);
  Theorem successorBound=fol_eq_rewrite_bounded(jb,topology_guarded_argument(sets.In,nextEq,domain,false),NULL);
  Theorem ad[2];ad[0]=cg_admissible(X,n,i,Y,ib,logic_weaken(local,nn),logic_weaken(local,pn),logic_weaken(local,mesh),logic_weaken(local,range));ad[1]=cg_admissible(X,n,si,Y,successorBound,logic_weaken(local,nn),logic_weaken(local,pn),logic_weaken(local,mesh),logic_weaken(local,range));
  Theorem geometry=topology_implication("subdivision-cell-geometry",n,i,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(local,nn),logic_weaken(local,pn)),inN));
  /* Endpoint membership is obtained from the interval's order, without
   * unfolding absolute value or the reciprocal arithmetic again. */
  Theorem ns=topology_walk_set_apply("nat-successor",i,i,ni),order=topology_implication("subdivision-order",term(boolean.Pair,i,si),n,bool_implications_conjoin(bool_implications_conjoin(ni,ns),logic_weaken(local,pn)));
  Theorem strict=logic_eq_rewrite(topology_ordinal_self_successor_member(i,local),logic_eq_symmetry(order));
  Theorem weak=topology_strict_to_weak(a,b,strict);
  Theorem inUnit[2],inside[2];Symbol ix[]={i,si},values[]={a,b};Theorem bounds[]={ib,successorBound};
  for(unsigned k=0;k<2;++k){
    inUnit[k]=topology_implication("subdivision-index-bounds",n,ix[k],bool_implications_conjoin(bool_implications_conjoin(logic_weaken(local,nn),logic_weaken(local,pn)),bounds[k]));
    Theorem unitAlias=topology_chain(topology_opened(require_real_unit_interval(topology_state),X,Y),proof_symm(topology_opened(require_real_interval(topology_state),boolean.False,boolean.True)));
    Theorem typed=logic_and_left(fol_rewrite(fol_rewrite(inUnit[k],proof_congruence(sets.In,proof_refl(values[k]),unitAlias)),topology_interval_member(values[k],boolean.False,boolean.True)));
    Theorem endpoints=bool_implications_conjoin(k?weak:logic_from_truth(local,le_reflexive(a)),k?logic_from_truth(local,le_reflexive(b)):weak);
    inside[k]=fol_rewrite_reverse(bool_implications_conjoin(typed,endpoints),topology_interval_member(values[k],a,b));
  }
  Theorem diameter=fol_apply_bounded(fol_all_eliminate(logic_and_right(geometry),term(boolean.Pair,a,b)),bool_implications_conjoin(inside[0],inside[1]),NULL);
  Theorem close=fol_apply_bounded(fol_all_eliminate(logic_weaken(local,pairs),term(boolean.Pair,a,b)),bool_implications_conjoin(bool_implications_conjoin(inUnit[0],inUnit[1]),diameter),NULL);
  Theorem overlap=topology_implication("sample-grid-overlap",term(boolean.Pair,cg_point(X,n,i),cg_point(X,n,si)),Y,bool_implications_conjoin(bool_implications_conjoin(ad[0],ad[1]),close));
  Theorem labels[2]={cg_label(X,Y,i,ib),cg_label(X,Y,j,jb)};
  labels[1]=topology_equal_chain(labels[1],topology_guarded_argument(require_sample_grid_block(topology_state),topology_guarded_argument(require_graph_apply(topology_state),topology_guarded_argument(require_subdivision_point(topology_state),nextEq,n,false),X,true),Y,false));
  Symbol pred=unary(boolean.Not,eq_value(term(require_intersection(topology_state),unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)),boolean.False));
  Theorem rewrite=fol_predicate_congruence(logic_eq_symmetry(logic_eq_congruence(boolean.Pair,labels[0],labels[1])),pred);
  overlap=fol_eq_rewrite_bounded(overlap,rewrite,NULL);
  Theorem shared=fol_all_intro(all,logic_curry(overlap));
  Theorem result=topology_implication("grid-chain-connected",term(boolean.Pair,n,f),grid,bool_implications_conjoin(nn,bool_implications_conjoin(each,shared)));
  result=fol_rewrite_reverse(result,proof_congruence(conn,topology_opened(require_curve_grid_family(topology_state),X,Y),proof_refl(grid)));
  (void)cell;fol_operators_end(extra,8);cg_end(&scopes);return result;
}
typedef struct {Symbol f,env,g,n,domain,family,labels,unit,h;Theorem continuous,mesh,range,nn,positive,control;} CGData;
static CGData cg_data(Symbol f,Symbol env,Theorem given) {
  CGData v={.f=f,.env=env,.g=get_thm(given)->x,.unit=require_real_unit_interval(topology_state)};
  v.h=unary(boolean.P1,env);v.n=term(require_curve_sample_count(topology_state),f,v.h);v.domain=unary(require_successor(topology_state),v.n);v.family=term(require_curve_grid_family(topology_state),f,env);v.labels=term(require_curve_sample_blocks(topology_state),f,env);
  v.continuous=logic_and_left(given);v.mesh=logic_and_left(logic_and_right(given));v.range=logic_and_right(logic_and_right(given));
  Theorem count=topology_implication("curve-sample-count-control",f,v.h,bool_implications_conjoin(v.continuous,v.mesh));v.nn=logic_and_left(count);Theorem large=logic_and_left(logic_and_right(count));v.control=logic_and_right(logic_and_right(count));
  v.positive=topology_strict_weak(boolean.False,boolean.True,v.n,logic_from_truth(v.g,real_one_positive(topology_state)),topology_strict_to_weak(boolean.True,v.n,large));return v;
}
static Theorem cg_family_open(CGData *v) {
  return topology_chain(topology_opened(require_curve_grid_family(topology_state),v->f,v->env),topology_opened(require_finite_family_union(topology_state),v->domain,v->labels));
}
static Theorem cg_sample_subset(CGData *v,Symbol i,Theorem index) {
  Symbol g=get_thm(index)->x,sample=cg_point(v->f,v->n,i),block=term(require_sample_grid_block(topology_state),sample,v->env),z=set_subset_witness(block,v->family),local=term(boolean.And,g,set_in(z,block));
  Theorem def=cg_family_open(v);ThmBody iu=topology_application(get_thm(def)->f,sets.Iunion);Theorem law=set_iunion_membership(z,iu.x,iu.y);
  Theorem label=cg_label(v->f,v->env,i,logic_weaken(local,index)),member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(local)),topology_guarded_argument(sets.In,logic_eq_symmetry(label),z,true),NULL);
  Theorem ex=fol_exists_intro(get_thm(law)->f,i,bool_implications_conjoin(logic_weaken(local,index),member));member=fol_rewrite_reverse(fol_rewrite_reverse(ex,law),proof_congruence(sets.In,proof_refl(z),def));
  return set_subset_intro(block,v->family,logic_curry(topology_matched(member,set_in(z,v->family))));
}
static Symbol cg_exterior(Symbol p,Symbol family) {
  Symbol outside=unary(require_plane_complement(topology_state),set_bigunion(family));
  return term(boolean.And,set_in(p,outside),unary(boolean.Not,unary(require_plane_bounded(topology_state),term(require_path_component(topology_state),p,outside))));
}
static void cg_geometry_prepare(void) {
  const char *deps[]={"curve-sample-count-control","subdivision-index-bounds","subdivision-sample-near","sample-grid-block","sample-grid-ball-barrier","exterior-antitone"};for(unsigned i=0;i<6;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  real_one_positive(topology_state);(void)fun_graph_value(topology_state,X,Y,X);
}
static void cg_geometry_scopes(FolFold folds[6]) {
  FolOperator ops[]={{require_function_graph(topology_state),2,2},{require_finite_family_union(topology_state),0,2},{require_closed_rectangle(topology_state),0,2},{require_plane_complement(topology_state),0,1},{require_plane_bounded(topology_state),0,1},{require_path_component(topology_state),0,2}};fol_operators_begin(folds,6,ops);
}
static Theorem continuous_sampled_grid_cover(void) {
  cg_geometry_prepare();CGScopes scopes;cg_begin(&scopes);FolFold folds[6];cg_geometry_scopes(folds);ThmBody law=cg_law("continuous-sampled-grid-cover");CGData v=cg_data(X,Y,logic_assume(law.x));
  Symbol p=fol_witness(law.y,false),guard=term(boolean.And,v.g,set_in(p,unary(require_curve_image(topology_state),X)));Theorem inImage=logic_and_right(logic_assume(guard));
  Theorem imageDef=topology_opened(require_curve_image(topology_state),X,X);ThmBody img=topology_application(get_thm(imageDef)->f,sets.Image);
  Theorem source=fol_rewrite(fol_rewrite(inImage,proof_congruence(sets.In,proof_refl(p),imageDef)),set_image_membership(p,img.x,img.y));Symbol t=fol_witness(get_thm(source)->y,true);Theorem origin=fol_exists_eliminate(source),inUnit=logic_and_left(origin),same=topology_matched(logic_and_right(origin),eq_value(p,term(require_graph_apply(topology_state),X,t)));
  Theorem nearby=topology_implication("subdivision-sample-near",v.n,t,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(guard,v.nn),logic_weaken(guard,v.positive)),inUnit));Symbol i=fol_witness(get_thm(nearby)->y,true);Theorem sample=fol_exists_eliminate(nearby),index=logic_and_left(sample),sampleUnit=logic_and_left(logic_and_right(sample)),distance=logic_and_right(logic_and_right(sample)),ib,nb;
  topology_finite_index_bounds(v.n,i,logic_weaken(guard,v.nn),index,&ib,&nb);
  Symbol a=term(require_subdivision_point(topology_state),i,v.n),center=cg_point(X,v.n,i);Theorem close=fol_apply_bounded(fol_all_eliminate(logic_weaken(guard,v.control),term(boolean.Pair,t,a)),bool_implications_conjoin(bool_implications_conjoin(inUnit,sampleUnit),distance),NULL);
  close=fol_eq_rewrite_bounded(close,topology_guarded_argument(require_real_less(topology_state),topology_guarded_argument(require_plane_distance(topology_state),logic_eq_symmetry(same),center,false),v.h,false),NULL);
  Symbol bounds=unary(boolean.P0,Y),box=term(require_closed_rectangle(topology_state),unary(boolean.P0,bounds),unary(boolean.P1,bounds));Theorem boxed=topology_subset_member(p,unary(require_curve_image(topology_state),X),box,logic_weaken(guard,v.range),inImage),typed=logic_and_left(fol_rewrite(boxed,topology_closed_rectangle_member(unary(boolean.P0,bounds),unary(boolean.P1,bounds),p)));
  Theorem inBall=fol_rewrite_reverse(bool_implications_conjoin(typed,close),topology_ball_membership(p,center,v.h));
  Theorem admissible=cg_admissible(X,v.n,i,Y,ib,logic_weaken(guard,v.nn),logic_weaken(guard,v.positive),logic_weaken(guard,v.mesh),logic_weaken(guard,v.range));
  Theorem filled=topology_implication("sample-grid-ball-barrier",center,term(boolean.Pair,Y,p),bool_implications_conjoin(admissible,inBall)),sub=cg_sample_subset(&v,i,ib);
  Symbol block=term(require_sample_grid_block(topology_state),center,Y),bad=term(boolean.And,guard,cg_exterior(p,v.family));Theorem supportSub=bool_implication_transitive(logic_weaken(bad,sub),set_bigunion_monotone(block,v.family)),antitone=topology_implication("exterior-antitone",term(boolean.Pair,set_bigunion(block),set_bigunion(v.family)),p,supportSub),outside=fol_apply_bounded(antitone,logic_and_right(logic_assume(bad)),NULL);
  Theorem denied=topology_negate_after_contradiction(logic_contradiction(outside,topology_matched(logic_weaken(bad,filled),unary(boolean.Not,get_thm(outside)->y)),boolean.False));
  Theorem result=fol_all_intro(law.y,logic_curry(denied));fol_operators_end(folds,6);cg_end(&scopes);return result;
}
static Theorem continuous_sampled_grid_support(void) {
  cg_geometry_prepare();CGScopes scopes;cg_begin(&scopes);FolFold folds[6];cg_geometry_scopes(folds);ThmBody law=cg_law("continuous-sampled-grid-support");CGData v=cg_data(X,Y,logic_assume(law.x));
  Symbol p=fol_witness(law.y,false),guard=term(boolean.And,v.g,set_in(p,set_bigunion(v.family)));ThmBody clause=topology_application(get_thm(fol_evaluate(p,fol_body(law.y,false)))->f,boolean.Impl);
  Theorem ex=fol_rewrite(logic_and_right(logic_assume(guard)),set_bigunion_membership(p,v.family));Symbol edge=fol_witness(get_thm(ex)->y,true);Theorem edges=fol_exists_eliminate(ex),edgeIn=logic_and_left(edges),onEdge=logic_and_right(edges),def=cg_family_open(&v);ThmBody iu=topology_application(get_thm(def)->f,sets.Iunion);
  ex=fol_rewrite(fol_rewrite(edgeIn,proof_congruence(sets.In,proof_refl(edge),def)),set_iunion_membership(edge,iu.x,iu.y));Symbol i=fol_witness(get_thm(ex)->y,true);Theorem chosen=fol_exists_eliminate(ex),index=logic_and_left(chosen),label=cg_label(X,Y,i,index);
  Theorem member=fol_eq_rewrite_bounded(logic_and_right(chosen),topology_guarded_argument(sets.In,label,edge,true),NULL);Symbol center=cg_point(X,v.n,i),block=term(require_sample_grid_block(topology_state),center,Y);
  Theorem bglaw=set_bigunion_membership(p,block),on=fol_rewrite_reverse(fol_exists_intro(get_thm(bglaw)->f,edge,bool_implications_conjoin(member,onEdge)),bglaw);
  Theorem admissible=cg_admissible(X,v.n,i,Y,index,logic_weaken(guard,v.nn),logic_weaken(guard,v.positive),logic_weaken(guard,v.mesh),logic_weaken(guard,v.range));
  Theorem props=topology_implication("sample-grid-block",center,Y,admissible),bound=fol_apply_bounded(fol_all_eliminate(logic_and_right(logic_and_right(props)),p),on,NULL);
  Theorem unit=topology_implication("subdivision-index-bounds",v.n,i,bool_implications_conjoin(bool_implications_conjoin(logic_weaken(guard,v.nn),logic_weaken(guard,v.positive)),index)),image=cg_image_member(X,term(require_subdivision_point(topology_state),i,v.n),unit);
  Theorem result=fol_all_intro(law.y,logic_curry(fol_exists_intro(clause.y,center,bool_implications_conjoin(image,bound))));fol_operators_end(folds,6);cg_end(&scopes);return result;
}
static Theorem cg_unit_type(Symbol t,Theorem member) {
  Theorem alias=topology_chain(topology_opened(require_real_unit_interval(topology_state),X,Y),proof_symm(topology_opened(require_real_interval(topology_state),boolean.False,boolean.True)));
  member=fol_rewrite(member,proof_congruence(sets.In,proof_refl(t),alias));return logic_and_left(fol_rewrite(member,topology_interval_member(t,boolean.False,boolean.True)));
}
static Theorem interval_composed_image(void) {
  const char *deps[]={"compose-value","segment-parameter-range","segment-parameter-covers","interval-weak-bounds"};for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  CGScopes scopes;cg_begin(&scopes);FolFold folds[5];FolOperator ops[]={{require_compose_curve(topology_state),0,2},{require_segment_parameter(topology_state),0,2},{require_curve_image_on(topology_state),0,2},{require_real_min(topology_state),0,2},{require_real_max(topology_state),0,2}};fol_operators_begin(folds,5,ops);
  ThmBody law=cg_law("interval-composed-image");Symbol g=law.x,a=unary(boolean.P0,Y),b=unary(boolean.P1,Y),parameter=term(require_segment_parameter(topology_state),a,b),curve=term(require_compose_curve(topology_state),X,parameter),interval=term(require_real_interval(topology_state),a,b),left=unary(require_curve_image(topology_state),curve),right=term(require_curve_image_on(topology_state),X,interval),unit=require_real_unit_interval(topology_state);Theorem directions[2];
  Theorem alias=topology_chain(topology_opened(require_curve_image(topology_state),curve,curve),proof_symm(topology_opened(require_curve_image_on(topology_state),curve,unit)));
  Symbol p=set_subset_witness(left,right),h=term(boolean.And,g,set_in(p,left));Theorem ex=fol_rewrite(fol_rewrite(logic_and_right(logic_assume(h)),proof_congruence(sets.In,proof_refl(p),alias)),curve_image_member(p,curve,unit));Symbol t=fol_witness(get_thm(ex)->y,true);Theorem parts=fol_exists_eliminate(ex),tu=logic_and_left(parts),same=logic_and_right(parts);Symbol value=term(require_graph_apply(topology_state),parameter,t);
  Theorem range=topology_implication("segment-parameter-range",Y,t,tu);Theorem realValue=logic_and_left(fol_rewrite(range,topology_interval_member(value,term(require_real_min(topology_state),a,b),term(require_real_max(topology_state),a,b))));
  Theorem endpoints=bool_implications_conjoin(bool_implications_conjoin(logic_from_truth(h,le_reflexive(a)),logic_weaken(h,logic_assume(g))),bool_implications_conjoin(logic_weaken(h,logic_assume(g)),logic_from_truth(h,le_reflexive(b))));
  Theorem bounds=topology_implication("interval-weak-bounds",Y,term(boolean.Pair,value,Y),bool_implications_conjoin(range,endpoints)),inside=fol_rewrite_reverse(bool_implications_conjoin(realValue,bounds),topology_interval_member(value,a,b)),evaluation=topology_implication("compose-value",term(boolean.Pair,X,parameter),t,cg_unit_type(t,tu));same=topology_equal_chain(same,evaluation);
  Theorem target=curve_image_member(p,X,interval),member=fol_rewrite_reverse(fol_exists_intro(get_thm(target)->f,value,bool_implications_conjoin(inside,same)),target);directions[0]=set_subset_intro(left,right,logic_curry(member));
  p=set_subset_witness(right,left);h=term(boolean.And,g,set_in(p,right));ex=fol_rewrite(logic_and_right(logic_assume(h)),curve_image_member(p,X,interval));Symbol u=fol_witness(get_thm(ex)->y,true);parts=fol_exists_eliminate(ex);same=logic_and_right(parts);
  ex=topology_implication("segment-parameter-covers",Y,u,logic_and_left(parts));t=fol_witness(get_thm(ex)->y,true);Theorem attained=fol_exists_eliminate(ex);tu=logic_and_left(attained);evaluation=topology_implication("compose-value",term(boolean.Pair,X,parameter),t,cg_unit_type(t,tu));evaluation=topology_equal_chain(evaluation,topology_guarded_argument(require_graph_apply(topology_state),logic_and_right(attained),X,true));same=topology_equal_chain(same,logic_eq_symmetry(evaluation));
  target=curve_image_member(p,curve,unit);member=fol_rewrite_reverse(fol_exists_intro(get_thm(target)->f,t,bool_implications_conjoin(tu,same)),target);member=fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(p),alias));directions[1]=set_subset_intro(right,left,logic_curry(member));
  Theorem result=fol_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(left,right));fol_operators_end(folds,5);cg_end(&scopes);return result;
}
static Theorem continuous_sampled_grid_endpoints(void) {
  cg_geometry_prepare();require_topology_theorem(topology_state,jordan_challenge("subdivision-endpoints"));
  CGScopes scopes;cg_begin(&scopes);FolFold folds[6];cg_geometry_scopes(folds);ThmBody law=cg_law("continuous-sampled-grid-endpoints");CGData v=cg_data(X,Y,logic_assume(law.x));
  Theorem ends=topology_implication("subdivision-endpoints",v.n,v.n,v.positive),indices[]={topology_natural_zero_successor(v.n,v.nn),topology_ordinal_self_successor_member(v.n,v.g)},result[2];Symbol k[]={boolean.False,v.n},values[]={boolean.False,boolean.True};
  for(unsigned i=0;i<2;++i){Theorem sub=cg_sample_subset(&v,k[i],indices[i]),eq=topology_guarded_argument(require_graph_apply(topology_state),i?logic_and_right(ends):logic_and_left(ends),X,true);eq=topology_guarded_argument(require_sample_grid_block(topology_state),eq,Y,false);result[i]=fol_eq_rewrite_bounded(sub,topology_guarded_argument(sets.Subset,eq,v.family,false),NULL);(void)values;}
  Theorem both=bool_implications_conjoin(result[0],result[1]);fol_operators_end(folds,6);cg_end(&scopes);return both;
}
TopologyDerivation topology_curve_sampling_derivation(const char *name) {
  if(!strcmp(name,"continuous-sampled-grid-endpoints"))return continuous_sampled_grid_endpoints;
  if(!strcmp(name,"interval-composed-image"))return interval_composed_image;
  if(!strcmp(name,"continuous-sampled-grid-cover"))return continuous_sampled_grid_cover;
  if(!strcmp(name,"continuous-sampled-grid-support"))return continuous_sampled_grid_support;
  if(!strcmp(name,"curve-sample-count-control"))return curve_sample_count_control;
  if(!strcmp(name,"continuous-sampled-grid-connected"))return continuous_sampled_grid_connected;
  return NULL;
}
