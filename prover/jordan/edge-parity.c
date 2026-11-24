#include "prover/topology/internal.h"
#include "definitions/jordan/edge-parity.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/edge-sets.h"

typedef struct {FolFold uniform[12],named[6];} EdgeParityScopes;
static void edge_parity_scopes(EdgeParityScopes *s) {
  topology_uniform_scopes(s->uniform);
  Symbol ops[]={require_edge_crossings(topology_state),require_edge_parity(topology_state),require_grid_edge_endpoints(topology_state),require_ray_crossing(topology_state),require_set_parity(topology_state),require_finite(topology_state)};
  FolOperator interfaces[6];for(unsigned i=0;i<6;++i)interfaces[i]=(FolOperator){ops[i],0,-1};
  fol_operators_begin(s->named,6,interfaces);
}
static void edge_parity_end(EdgeParityScopes *s) {
  fol_operators_end(s->named,6);topology_uniform_end(s->uniform);
}
static Theorem crossing_selection(Symbol a,Symbol data,ThmBody *selection) {
  Theorem d=topology_opened(require_edge_crossings(topology_state),a,data);
  *selection=topology_application(get_thm(d)->f,require_select(topology_state));return d;
}
static Theorem crossing_member(Symbol z,Symbol a,Symbol data) {
  ThmBody s;Theorem d=crossing_selection(a,data,&s);
  return topology_chain(proof_congruence(sets.In,proof_refl(z),d),set_select_membership(z,s.x,s.y));
}
static Theorem crossing_subset(Symbol a,Symbol data) {
  ThmBody s;Theorem d=crossing_selection(a,data,&s);
  return logic_close(fol_rewrite_reverse(logic_from_truth(boolean.True,set_select_subset(s.x,s.y)),proof_congruence(sets.Subset,d,proof_refl(a))));
}
PROFILE_STATIC_PROOF(edge_crossings_union,(void),()) {
  EdgeParityScopes scopes;edge_parity_scopes(&scopes);
  Symbol cross=require_edge_crossings(topology_state),a=boolean.P0,b=boolean.P1,ab=set_union2(a,b),ca=term(cross,a,Y),cb=term(cross,b,Y),lhs=term(cross,ab,Y),rhs=set_union2(ca,cb);Theorem directions[2];
  for(unsigned i=0;i<2;++i) {
    Symbol from=i?rhs:lhs,to=i?lhs:rhs,z=set_subset_witness(from,to),g=term(boolean.And,boolean.True,set_in(z,from));
    Theorem left=crossing_member(z,ab,Y);ThmBody land=topology_application(get_thm(left)->f,boolean.And);
    left=topology_chain(left,proof_congruence(boolean.And,set_union2_membership(z,a,b),proof_refl(land.y)));
    Theorem right=topology_chain(set_union2_membership(z,ca,cb),proof_congruence(boolean.Or,crossing_member(z,a,Y),crossing_member(z,b,Y)));
    Symbol atoms[]={set_in(z,a),set_in(z,b),land.y};
    Theorem eq=topology_chain(left,topology_chain(boolean_equation(get_thm(left)->f,get_thm(right)->f,3,atoms),proof_symm(right)));
    Theorem member=i?fol_rewrite_reverse(logic_and_right(logic_assume(g)),eq):fol_rewrite(logic_and_right(logic_assume(g)),eq);
    directions[i]=set_subset_intro(from,to,logic_curry(member));
  }
  Theorem result=logic_close(fol_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(lhs,rhs)));
  edge_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(edge_crossings_finite,(void),()) {
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-subset"));
  EdgeParityScopes scopes;edge_parity_scopes(&scopes);Symbol g=unary(require_finite(topology_state),X),c=term(require_edge_crossings(topology_state),X,Y);
  Theorem sub=logic_from_truth(g,crossing_subset(X,Y));
  Theorem result=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-subset",c,X)),bool_implications_conjoin(logic_assume(g),sub),NULL);
  edge_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(edge_parity_union,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("edge-crossings-union"));
  require_topology_theorem(topology_state,jordan_challenge("edge-crossings-finite"));
  require_cardinal_theorem(topology_state,cardinal_challenge("finite-parity-disjoint-union"));
  EdgeParityScopes scopes;edge_parity_scopes(&scopes);
  Symbol c=definition_require(topology_state,&jordan_challenge("edge-parity-union")->recipe),g=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl).x;
  Symbol a=boolean.P0,b=boolean.P1,cross=require_edge_crossings(topology_state),ca=term(cross,a,Y),cb=term(cross,b,Y),sp=require_set_parity(topology_state),p=require_edge_parity(topology_state),xor=require_xor(topology_state);
  Theorem given=logic_assume(g),tail=logic_and_right(given),fa=topology_implication("edge-crossings-finite",a,Y,logic_and_left(given)),fb=topology_implication("edge-crossings-finite",b,Y,logic_and_left(tail));
  Theorem da=fol_apply_bounded(logic_from_truth(g,proof_equation(set_disjoint_subset(a,b,cb))),bool_implications_conjoin(logic_and_right(tail),logic_from_truth(g,crossing_subset(b,Y))),NULL);
  da=fol_rewrite(da,set_disjoint_symmetric(a,cb));
  Theorem apart=fol_apply_bounded(logic_from_truth(g,proof_equation(set_disjoint_subset(cb,a,ca))),bool_implications_conjoin(da,logic_from_truth(g,crossing_subset(a,Y))),NULL);apart=fol_rewrite(apart,set_disjoint_symmetric(cb,ca));
  Theorem result=fol_apply_bounded(logic_from_truth(g,topology_cardinal_truth("finite-parity-disjoint-union",ca,cb)),bool_implications_conjoin(fa,bool_implications_conjoin(fb,apart)),NULL);
  Theorem split=topology_exact_truth(topology_truth("edge-crossings-union",term(boolean.Pair,a,b),Y));
  Theorem left=topology_chain(topology_opened(p,set_union2(a,b),Y),proof_diagonal_congruence(sp,split));
  Theorem right=proof_congruence(xor,topology_opened(p,a,Y),topology_opened(p,b,Y));
  result=fol_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,left,right));
  edge_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(edge_parity_three_paths,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("edge-parity-union"));
  EdgeParityScopes scopes;edge_parity_scopes(&scopes);
  Symbol c=definition_require(topology_state,&jordan_challenge("edge-parity-three-paths")->recipe),g=topology_application(get_thm(topology_opened(c,X,Y))->f,boolean.Impl).x;
  Symbol a[]={boolean.P0,unary(boolean.P0,boolean.P1),unary(boolean.P1,boolean.P1)},xor=require_xor(topology_state),p=require_edge_parity(topology_state);
  Theorem given=logic_assume(g),fin=logic_and_left(given),apart=logic_and_right(given),fs[]={logic_and_left(fin),logic_and_left(logic_and_right(fin)),logic_and_right(logic_and_right(fin))},ds[]={logic_and_left(apart),logic_and_left(logic_and_right(apart)),logic_and_right(logic_and_right(apart))},laws[3];
  unsigned left[]={0,0,1},right[]={1,2,2};
  for(unsigned i=0;i<3;++i)laws[i]=topology_implication("edge-parity-union",term(boolean.Pair,a[left[i]],a[right[i]]),Y,bool_implications_conjoin(fs[left[i]],bool_implications_conjoin(fs[right[i]],ds[i])));
  Theorem combined=logic_eq_congruence(xor,laws[0],logic_eq_congruence(xor,laws[1],laws[2]));
  ThmBody eq=topology_application(get_thm(combined)->y,equality_axioms.Eq);Symbol atoms[]={term(p,a[0],Y),term(p,a[1],Y),term(p,a[2],Y)};
  Theorem result=topology_equal_chain(combined,topology_exact_under(g,boolean_equation(eq.y,boolean.False,3,atoms)));
  edge_parity_end(&scopes);return result;
}
static Theorem crossing_record(Symbol edge,Symbol point) {
  Symbol cross=require_ray_crossing(topology_state),record=term(boolean.Pair,unary(boolean.P0,edge),unary(boolean.P1,edge));
  Theorem first=topology_opened(cross,edge,point),second=topology_opened(cross,record,point);
  return topology_chain(first,topology_chain(fol_equal(get_thm(first)->f,get_thm(second)->f),proof_symm(second)));
}
PROFILE_STATIC_PROOF(ray_crossing_same_edge,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-symmetric"));
  EdgeParityScopes scopes;edge_parity_scopes(&scopes);
  Symbol a=boolean.P0,b=boolean.P1,cross=require_ray_crossing(topology_state),g=term(require_same_grid_edge(topology_state),a,b);
  Theorem cases=fol_rewrite(logic_assume(g),topology_opened(require_same_grid_edge(topology_state),a,b));
  ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);Symbol cond[]={choices.x,choices.y};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,cond[i]);Theorem part=logic_and_right(logic_assume(h));
    Theorem endpoints=logic_eq_congruence(boolean.Pair,logic_and_left(part),logic_and_right(part));
    Theorem start=topology_equal_chain(topology_exact_under(h,crossing_record(a,Y)),topology_guarded_argument(cross,endpoints,Y,false));
    Theorem end=i?proof_symm(topology_exact_truth(topology_truth("ray-crossing-symmetric",b,Y))):proof_symm(crossing_record(b,Y));
    branches[i]=topology_equal_chain(start,topology_exact_under(h,end));
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);edge_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(grid_edge_selected_crossing,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-trace-equality"));
  require_topology_theorem(topology_state,jordan_challenge("ray-crossing-same-edge"));
  EdgeParityScopes scopes;edge_parity_scopes(&scopes);FolFold extra[2];
  Symbol edge=require_grid_edge(topology_state),axis=require_axis_trace(topology_state),grid=unary(boolean.P0,Y),z=unary(boolean.P1,Y),g=term(edge,X,grid),e=term(axis,boolean.P0,boolean.P1);
  fol_fold_begin(extra,edge);fol_fold_begin(extra+1,axis);
  Theorem selected=topology_opened(require_grid_edge_endpoints(topology_state),e,grid);ThmBody choose=topology_application(get_thm(selected)->f,quantifiers.Choice);
  Symbol ex=unary(quantifiers.Exists,choose.x),w=fol_witness(ex,true);
  Theorem reflexive=logic_from_truth(g,proof_equation(eq_reflexive(e)));
  Theorem exists=fol_exists_intro(ex,X,bool_implications_conjoin(logic_assume(g),reflexive));
  Theorem parts=fol_exists_eliminate(exists),both=bool_implications_conjoin(logic_and_left(parts),logic_assume(g));
  Theorem same=topology_implication("grid-edge-trace-equality",term(boolean.Pair,w,X),grid,bool_implications_conjoin(both,logic_eq_symmetry(logic_and_right(parts))));
  Theorem result=topology_implication("ray-crossing-same-edge",term(boolean.Pair,w,X),z,same);
  selected=topology_chain(selected,fol_equal(get_thm(selected)->f,w));
  result=topology_equal_chain(topology_exact_under(g,proof_congruence(require_ray_crossing(topology_state),selected,proof_refl(z))),result);
  fol_fold_end(extra+1);fol_fold_end(extra);edge_parity_end(&scopes);return result;
}
typedef struct {
  Symbol grid,z,g,family,indices,selected,image,body;
  ThmBody edgeImage,indexSelect,edgeSelect;
  Theorem familyDef,indexDef,edgeDef,indexed;
} PolygonParityData;
static void polygon_parity_data(PolygonParityData *v) {
  v->grid=unary(boolean.P0,Y);v->z=unary(boolean.P1,Y);v->g=term(require_grid_polygon(topology_state),X,v->grid);
  v->family=unary(require_polygon_edge_set(topology_state),X);v->indices=term(require_polygon_crossings(topology_state),X,v->z);v->selected=term(require_edge_crossings(topology_state),v->family,Y);
  v->familyDef=topology_opened(require_polygon_edge_set(topology_state),X,X);v->edgeImage=topology_application(get_thm(v->familyDef)->f,sets.Image);v->body=v->edgeImage.y;
  v->indexDef=topology_opened(require_polygon_crossings(topology_state),X,v->z);v->indexSelect=topology_application(get_thm(v->indexDef)->f,require_select(topology_state));
  v->edgeDef=crossing_selection(v->family,Y,&v->edgeSelect);v->image=set_image(v->indices,v->body);
  v->indexed=topology_implication("grid-polygon-indexed-edges",X,v->grid,logic_assume(v->g));
}
static Theorem polygon_index_member(PolygonParityData *v,Symbol k) {
  Theorem d=proof_congruence(sets.In,proof_refl(k),v->indexDef);
  return topology_chain(d,set_select_membership(k,v->indexSelect.x,v->indexSelect.y));
}
/* Equality of the two rounded predicates, with the index bound retained. */
static Theorem polygon_crossing_predicate(PolygonParityData *v,Symbol k,Theorem bound) {
  Symbol h=get_thm(bound)->x,edge=term(require_polygon_edge(topology_state),X,k),trace=term(require_polygon_edge_trace(topology_state),X,k),cross=require_ray_crossing(topology_state),ends=require_grid_edge_endpoints(topology_state);
  Theorem valid=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,v->indexed),k),bound,NULL);
  Theorem selected=topology_implication("grid-edge-selected-crossing",edge,Y,valid);
  Theorem traceEq=topology_polygon_trace_as_axis(X,k);
  Theorem point=proof_congruence(ends,traceEq,proof_refl(v->grid));point=proof_congruence(cross,point,proof_refl(v->z));
  Theorem same=topology_equal_chain(topology_exact_under(h,point),selected);
  same=fol_predicate_congruence(same,context.Bvar0);
  Theorem left=fol_evaluate(trace,v->edgeSelect.y),right=fol_evaluate(k,v->indexSelect.y);
  return fol_align_conclusion_bounded(same,eq_value(get_thm(left)->f,get_thm(right)->f),NULL);
}
typedef struct {EdgeParityScopes base;FolFold extra[8];} PolygonParityScopes;
static void polygon_parity_scopes(PolygonParityScopes *s) {
  edge_parity_scopes(&s->base);
  Symbol ops[]={require_polygon_edge_set(topology_state),require_polygon_crossings(topology_state),require_polygon_edge_trace(topology_state),require_polygon_edge(topology_state),require_grid_polygon(topology_state),require_grid_edge(topology_state),require_axis_trace(topology_state),require_polygon_parity(topology_state)};
  FolOperator interfaces[8];for(unsigned i=0;i<8;++i)interfaces[i]=(FolOperator){ops[i],0,-1};fol_operators_begin(s->extra,8,interfaces);
}
static void polygon_parity_end(PolygonParityScopes *s) {fol_operators_end(s->extra,8);edge_parity_end(&s->base);}
PROFILE_STATIC_PROOF(polygon_edge_crossings,(void),()) {
  require_topology_theorem(topology_state,jordan_challenge("grid-edge-selected-crossing"));
  require_topology_theorem(topology_state,jordan_challenge("grid-polygon-indexed-edges"));
  PolygonParityScopes scopes;polygon_parity_scopes(&scopes);PolygonParityData v;polygon_parity_data(&v);Theorem directions[2];
  for(unsigned side=0;side<2;++side) {
    Symbol from=side?v.image:v.selected,to=side?v.selected:v.image,e=set_subset_witness(from,to),h=term(boolean.And,v.g,set_in(e,from));
    Theorem assumed=logic_and_right(logic_assume(h)),ex,predicate=0,parts;
    if(!side) {
      parts=fol_rewrite(assumed,crossing_member(e,v.family,Y));predicate=logic_and_right(parts);
      Theorem expand=topology_chain(proof_congruence(sets.In,proof_refl(e),v.familyDef),set_image_membership(e,v.edgeImage.x,v.body));
      ex=fol_rewrite(logic_and_left(parts),expand);
    } else ex=fol_rewrite(assumed,set_image_membership(e,v.indices,v.body));
    Symbol k=fol_witness(get_thm(ex)->y,true),trace=term(require_polygon_edge_trace(topology_state),X,k);parts=fol_exists_eliminate(ex);
    Theorem bound,same=fol_align_conclusion_bounded(logic_and_right(parts),eq_value(e,trace),NULL),indexMember;
    if(!side) {
      bound=logic_and_left(parts);
      Theorem pred=fol_rewrite(predicate,fol_evaluate(e,v.edgeSelect.y));
      pred=fol_eq_rewrite_bounded(pred,fol_predicate_congruence(same,v.edgeSelect.y),NULL);
      pred=fol_eq_rewrite_bounded(pred,polygon_crossing_predicate(&v,k,bound),NULL);
      pred=fol_rewrite_reverse(pred,fol_evaluate(k,v.indexSelect.y));
      indexMember=fol_rewrite_reverse(bool_implications_conjoin(bound,pred),polygon_index_member(&v,k));
      Theorem im=set_image_membership(e,v.indices,v.body);
      Theorem member=fol_rewrite_reverse(fol_exists_intro(get_thm(im)->f,k,bool_implications_conjoin(indexMember,same)),im);
      directions[side]=set_subset_intro(from,to,logic_curry(member));
    } else {
      indexMember=fol_rewrite(logic_and_left(parts),polygon_index_member(&v,k));bound=logic_and_left(indexMember);
      Theorem pred=fol_rewrite(logic_and_right(indexMember),fol_evaluate(k,v.indexSelect.y));
      pred=fol_eq_rewrite_bounded(pred,logic_eq_symmetry(polygon_crossing_predicate(&v,k,bound)),NULL);
      pred=fol_eq_rewrite_bounded(pred,fol_predicate_congruence(logic_eq_symmetry(same),v.edgeSelect.y),NULL);
      Theorem im=set_image_membership(e,v.edgeImage.x,v.body);
      Theorem inFamily=fol_rewrite_reverse(fol_exists_intro(get_thm(im)->f,k,bool_implications_conjoin(bound,same)),im);
      inFamily=fol_rewrite_reverse(inFamily,proof_congruence(sets.In,proof_refl(e),v.familyDef));
      pred=fol_rewrite_reverse(pred,fol_evaluate(e,v.edgeSelect.y));
      Theorem member=fol_rewrite_reverse(bool_implications_conjoin(inFamily,pred),crossing_member(e,v.family,Y));
      directions[side]=set_subset_intro(from,to,logic_curry(member));
    }
  }
  Theorem result=fol_rewrite(bool_implications_conjoin(directions[0],directions[1]),set_extensionality(v.selected,v.image));
  polygon_parity_end(&scopes);return result;
}
PROFILE_STATIC_PROOF(polygon_edge_parity,(void),()) {
  const char *deps[]={"polygon-edge-crossings","polygon-edge-trace-injective","grid-polygon-indexed-edges"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_cardinal_theorem(topology_state,cardinal_challenge("cardinality-invariant"));
  PolygonParityScopes scopes;polygon_parity_scopes(&scopes);PolygonParityData v;polygon_parity_data(&v);
  FolFold extra[3];Symbol ops[]={require_cardinality(topology_state),require_natural_parity(topology_state),require_function_graph(topology_state)};fol_fold_begin(extra,ops[0]);fol_fold_begin(extra+1,ops[1]);fol_fold_binder_begin(extra+2,ops[2],2);
  Symbol criterion=fun_graph_injectivity_predicate(v.indices,v.body),w=fol_witness(criterion,false),i=unary(boolean.P0,w),j=unary(boolean.P1,w);
  ThmBody at=topology_application(get_thm(fol_evaluate(w,fol_body(criterion,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,v.g,at.x);Theorem members=logic_and_right(logic_assume(h));
  Theorem first=logic_and_left(fol_rewrite(logic_and_left(members),polygon_index_member(&v,i))),second=logic_and_left(fol_rewrite(logic_and_right(members),polygon_index_member(&v,j)));
  Theorem polygon=logic_weaken(h,logic_assume(v.g));
  Theorem simple=logic_and_left(fol_rewrite(polygon,topology_opened(require_grid_polygon(topology_state),X,v.grid)));
  Theorem valid=logic_and_left(fol_rewrite(simple,topology_opened(require_vertex_simple_walk(topology_state),X,X)));
  Theorem natural=logic_and_left(fol_rewrite(valid,topology_walk_structure(X)));
  Theorem next=topology_walk_next_as_successor(topology_walk_count(X),natural);
  first=fol_eq_rewrite_bounded(first,topology_guarded_argument(sets.In,next,i,true),NULL);
  second=fol_eq_rewrite_bounded(second,topology_guarded_argument(sets.In,next,j,true),NULL);
  Theorem rule=topology_implication("polygon-edge-trace-injective",X,term(boolean.Pair,v.grid,term(boolean.Pair,i,j)),bool_implications_conjoin(logic_weaken(h,logic_assume(v.g)),bool_implications_conjoin(first,second)));
  Theorem all=fol_all_intro(criterion,logic_curry(rule)),injection=bool_implication_transitive(all,fun_graph_injective(topology_state,v.indices,v.body));
  Theorem domain=logic_from_truth(v.g,fun_graph_domain(topology_state,v.indices,v.body)),range=logic_from_truth(v.g,fun_graph_range(topology_state,v.indices,v.body));
  Symbol graph=fun_graph(topology_state,v.indices,v.body);
  Theorem size=bool_implication_transitive(bool_implications_conjoin(injection,bool_implications_conjoin(domain,range)),cardinal_bijection_cardinality(topology_state,v.indices,v.image,graph));
  Theorem same=fol_object_congruence(size,unary(ops[1],context.Bvar0));Symbol sp=require_set_parity(topology_state);
  same=topology_equal_chain(topology_exact_under(v.g,topology_opened(sp,v.indices,v.indices)),topology_equal_chain(same,topology_exact_under(v.g,proof_symm(topology_opened(sp,v.image,v.image)))));
  Theorem crossings=topology_implication("polygon-edge-crossings",X,Y,logic_assume(v.g));
  Theorem result=topology_equal_chain(topology_exact_under(v.g,topology_opened(require_edge_parity(topology_state),v.family,Y)),fol_object_congruence(crossings,unary(sp,context.Bvar0)));
  result=topology_equal_chain(result,logic_eq_symmetry(same));
  result=topology_equal_chain(result,topology_exact_under(v.g,proof_symm(topology_opened(require_polygon_parity(topology_state),X,v.z))));
  fol_fold_end(extra+2);fol_fold_end(extra+1);fol_fold_end(extra);polygon_parity_end(&scopes);return result;
}
TopologyDerivation topology_edge_parity_derivation(const char *name) {
  if(!strcmp(name,"edge-crossings-union"))return edge_crossings_union;
  if(!strcmp(name,"edge-crossings-finite"))return edge_crossings_finite;
  if(!strcmp(name,"edge-parity-union"))return edge_parity_union;
  if(!strcmp(name,"edge-parity-three-paths"))return edge_parity_three_paths;
  if(!strcmp(name,"ray-crossing-same-edge"))return ray_crossing_same_edge;
  if(!strcmp(name,"grid-edge-selected-crossing"))return grid_edge_selected_crossing;
  if(!strcmp(name,"polygon-edge-crossings"))return polygon_edge_crossings;
  if(!strcmp(name,"polygon-edge-parity"))return polygon_edge_parity;
  return NULL;
}
