#include "prover/topology/internal.h"

/* Two missing radial sides join the four sectors into two chains. The C
 * traversal chooses a chain; every link and composition is a kernel proof. */
static Theorem sector_path(unsigned from,unsigned to,unsigned mask,Symbol labels[4],Theorem links[4],Symbol guard) {
  unsigned queue[4],parent[4],via[4],head=0,tail=1;bool seen[4]={false,false,false,false};
  queue[0]=from;seen[from]=true;
  while(head<tail && !seen[to]) {
    unsigned current=queue[head++];
    for(unsigned e=0;e<4;++e)if(mask&(1u<<e)) {
      unsigned next=current==e?(e+1)%4:current==(e+1)%4?e:4;
      if(next==4 || seen[next])continue;
      seen[next]=true;parent[next]=current;via[next]=e;queue[tail++]=next;
    }
  }
  if(!seen[to])return 0;
  unsigned path[4],length=0,current=to;
  while(current!=from){path[length++]=current;current=parent[current];}
  Theorem result=0;current=from;
  while(length) {
    unsigned next=path[--length],edge=via[next];
    Theorem link=current==edge?links[edge]:logic_eq_symmetry(links[edge]);
    result=result?topology_equal_chain(result,link):link;current=next;
  }
  return result?result:topology_exact_under(guard,proof_refl(labels[from]));
}
static void sector_links(unsigned mask,Symbol ht,Symbol vt,Symbol hs[2],Symbol vs[2],
                         Symbol data,Symbol outside,Symbol points[4],
                         Theorem coordinate,Theorem valid,Theorem missing,Theorem links[4]) {
  Theorem horiz=logic_and_left(coordinate),vert=logic_and_right(coordinate);unsigned count=0;
  for(unsigned side=0;side<4;++side)if(mask&(1u<<side)) {
    bool vertical=!(side&1);unsigned span=side==1 || side==2;
    Symbol descriptor=term(boolean.Pair,vertical?ht:vt,vertical?vs[span]:hs[span]);
    Theorem normal=vertical?horiz:vert,varying=vertical?(span?logic_and_right(vert):logic_and_left(vert)):(span?logic_and_right(horiz):logic_and_left(horiz));
    Theorem absence=count++?logic_and_right(missing):logic_and_left(missing);
    Theorem condition=bool_implications_conjoin(bool_implications_conjoin(normal,varying),bool_implications_conjoin(valid,absence));
    Theorem connection=topology_implication(vertical?"vertical-cell-points-joined":"horizontal-cell-points-joined",descriptor,data,condition);
    unsigned left=side==0?0:side==1?1:side==2?3:0,right=side==0?1:side==1?2:side==2?2:3;
    Theorem equality=topology_implication("path-component-equal",term(boolean.Pair,points[left],points[right]),outside,connection);
    links[side]=side<2?equality:logic_eq_symmetry(equality);
  }
}
static Theorem grid_vertex_sides(const char *name,unsigned first,unsigned second) {
  const char *deps[]={"horizontal-cell-points-joined","vertical-cell-points-joined","path-component-equal"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold uniform[12],folds[10];topology_uniform_scopes(uniform);
  Symbol next=require_next_coordinate(topology_state),polygon=require_grid_polygon(topology_state),omit=require_polygon_omits_edge(topology_state),pair=require_complex_pair(topology_state),point=require_grid_cell_point(topology_state),component=require_path_component(topology_state),comp=require_plane_complement(topology_state),trace=require_polygon_trace(topology_state),joined=require_path_joined(topology_state),rectangle=require_open_rectangle(topology_state);
  Symbol ops[]={next,polygon,omit,pair,point,component,comp,trace,joined,rectangle};
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ht=boolean.P0,vt=boolean.P1,a=unary(boolean.P0,ht),b=unary(boolean.P0,unary(boolean.P1,ht)),c=unary(boolean.P1,unary(boolean.P1,ht)),d=unary(boolean.P0,vt),e=unary(boolean.P0,unary(boolean.P1,vt)),f=unary(boolean.P1,unary(boolean.P1,vt));
  Symbol hs[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)},vs[]={term(boolean.Pair,d,e),term(boolean.Pair,e,f)},w=unary(boolean.P1,Y),outside=unary(comp,unary(trace,w));
  Symbol cells[]={term(boolean.Pair,hs[0],vs[0]),term(boolean.Pair,hs[1],vs[0]),term(boolean.Pair,hs[1],vs[1]),term(boolean.Pair,hs[0],vs[1])},labels[4],points[4];
  for(unsigned i=0;i<4;++i){points[i]=unary(point,cells[i]);labels[i]=term(component,points[i],outside);}
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),coordinate=logic_and_left(given),rest=logic_and_right(given),valid=logic_and_left(rest),missing=logic_and_right(rest),links[4]={0};
  unsigned mask=15u^(1u<<first)^(1u<<second);
  proof_profile_enter("vertex sides: cross the omitted sides");
  sector_links(mask,ht,vt,hs,vs,Y,outside,points,coordinate,valid,missing,links);
  proof_profile_leave();proof_profile_enter("vertex sides: identify the component pairs");
  unsigned target=second,other=(second+1)%4;
  Theorem left=sector_path(first,target,mask,labels,links,g);
  bool reverse=!left;
  if(reverse){target=(second+1)%4;other=second;left=sector_path(first,target,mask,labels,links,g);}
  Theorem right=sector_path((first+1)%4,other,mask,labels,links,g);
  theory_require(left && right,"two omitted sides connect the selected component pairs");
  Theorem both=logic_eq_congruence(boolean.Pair,left,right),result=fol_object_congruence(both,term(sets.Upair,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
  if(reverse)result=topology_equal_chain(result,topology_exact_under(g,set_upair_commutative(labels[target],labels[other])));
  proof_profile_leave();for(int i=9;i>=0;--i)fol_fold_end(folds+i);topology_uniform_end(uniform);return result;
}
static Theorem grid_vertex_south_north_components(void){return grid_vertex_sides("grid-vertex-south-north-components",0,2);}
static Theorem grid_vertex_east_west_components(void){return grid_vertex_sides("grid-vertex-east-west-components",1,3);}
static Theorem grid_vertex_south_east_components(void){return grid_vertex_sides("grid-vertex-south-east-components",0,1);}
static Theorem grid_vertex_east_north_components(void){return grid_vertex_sides("grid-vertex-east-north-components",1,2);}
static Theorem grid_vertex_north_west_components(void){return grid_vertex_sides("grid-vertex-north-west-components",2,3);}
static Theorem grid_vertex_west_south_components(void){return grid_vertex_sides("grid-vertex-west-south-components",3,0);}

/* Reachability in the four-sector graph chooses the proof, not its truth.
 * For different chains, an assumed equality would identify the two sides of
 * the selected separating edge. Every graph link is a checked equality. */
static Theorem sector_different(unsigned i,unsigned j,unsigned anchor,unsigned mask,
                                Symbol labels[4],Theorem links[4],Theorem separated) {
  Symbol g=get_thm(separated)->x;unsigned other=(anchor+1)%4;
  Theorem left=sector_path(anchor,i,mask,labels,links,g),right;
  bool reverse=!left;
  if(reverse){left=sector_path(other,i,mask,labels,links,g);right=sector_path(anchor,j,mask,labels,links,g);}
  else right=sector_path(other,j,mask,labels,links,g);
  theory_require(left && right,"each sector belongs to one side of the separating edge");
  Symbol h=term(boolean.And,g,eq_value(labels[i],labels[j]));
  Theorem equal=topology_equal_chain(logic_weaken(h,left),topology_equal_chain(logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,right))));
  if(reverse)equal=logic_eq_symmetry(equal);
  equal=fol_align_conclusion_bounded(equal,topology_application(get_thm(separated)->y,boolean.Not).x,NULL);
  return topology_negate_after_contradiction(logic_contradiction(equal,logic_weaken(h,separated),boolean.False));
}
static Theorem grid_vertex_transfer(const char *name,unsigned first,unsigned second) {
  const char *deps[]={"horizontal-cell-points-joined","vertical-cell-points-joined","path-component-equal"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold uniform[12],folds[10];topology_uniform_scopes(uniform);
  Symbol next=require_next_coordinate(topology_state),polygon=require_grid_polygon(topology_state),omit=require_polygon_omits_edge(topology_state),pair=require_complex_pair(topology_state),point=require_grid_cell_point(topology_state),component=require_path_component(topology_state),comp=require_plane_complement(topology_state),trace=require_polygon_trace(topology_state),joined=require_path_joined(topology_state),rectangle=require_open_rectangle(topology_state);
  Symbol ops[]={next,polygon,omit,pair,point,component,comp,trace,joined,rectangle};
  for(unsigned i=0;i<10;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol ht=boolean.P0,vt=boolean.P1,a=unary(boolean.P0,ht),b=unary(boolean.P0,unary(boolean.P1,ht)),c=unary(boolean.P1,unary(boolean.P1,ht)),d=unary(boolean.P0,vt),e=unary(boolean.P0,unary(boolean.P1,vt)),f=unary(boolean.P1,unary(boolean.P1,vt));
  Symbol hs[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)},vs[]={term(boolean.Pair,d,e),term(boolean.Pair,e,f)};
  Symbol cells[]={term(boolean.Pair,hs[0],vs[0]),term(boolean.Pair,hs[1],vs[0]),term(boolean.Pair,hs[1],vs[1]),term(boolean.Pair,hs[0],vs[1])},points[4],labels[2][4];
  Symbol grid=unary(boolean.P0,Y),walks=unary(boolean.P1,Y),w[]={unary(boolean.P0,walks),unary(boolean.P1,walks)};
  for(unsigned i=0;i<4;++i)points[i]=unary(point,cells[i]);
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  ThmBody law=topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);Symbol g=law.x;
  Theorem given=logic_assume(g),coords=logic_and_left(given),both=logic_and_right(given),conditions[]={logic_and_left(both),logic_and_right(both)},links[2][4]={{0}},separated[2];
  unsigned mask=15u^(1u<<first)^(1u<<second);
  for(unsigned p=0;p<2;++p){
    Symbol outside=unary(comp,unary(trace,w[p]));
    for(unsigned i=0;i<4;++i)labels[p][i]=term(component,points[i],outside);
    Theorem info=logic_and_right(conditions[p]);separated[p]=logic_and_right(info);
    sector_links(mask,ht,vt,hs,vs,term(boolean.Pair,grid,w[p]),outside,points,coords,logic_and_left(conditions[p]),logic_and_left(info),links[p]);
  }
  Theorem result=0;
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){
    Symbol formula[]={eq_value(labels[0][i],labels[0][j]),eq_value(labels[1][i],labels[1][j])};
    Theorem paths[]={sector_path(i,j,mask,labels[0],links[0],g),sector_path(i,j,mask,labels[1],links[1],g)},directions[2];
    theory_require((paths[0]!=0)==(paths[1]!=0),"same omitted-side graph");
    if(paths[0]){
      directions[0]=logic_curry(logic_weaken(term(boolean.And,g,formula[0]),paths[1]));
      directions[1]=logic_curry(logic_weaken(term(boolean.And,g,formula[1]),paths[0]));
    }else for(unsigned p=0;p<2;++p){
      Theorem denied=sector_different(i,j,first,mask,labels[p],links[p],separated[p]);
      denied=fol_align_conclusion_bounded(denied,unary(boolean.Not,formula[p]),NULL);
      Symbol h=term(boolean.And,g,formula[p]);
      directions[p]=logic_curry(logic_contradiction(logic_and_right(logic_assume(h)),logic_weaken(h,denied),formula[1-p]));
    }
    Theorem equal=logic_equivalence(directions[0],directions[1]);
    result=result?bool_implications_conjoin(result,equal):equal;
  }
  for(int i=9;i>=0;--i)fol_fold_end(folds+i);
  topology_uniform_end(uniform);return result;
}
static Theorem grid_vertex_south_north_transfer(void){return grid_vertex_transfer("grid-vertex-south-north-transfer",0,2);}
static Theorem grid_vertex_east_west_transfer(void){return grid_vertex_transfer("grid-vertex-east-west-transfer",1,3);}
static Theorem grid_vertex_south_east_transfer(void){return grid_vertex_transfer("grid-vertex-south-east-transfer",0,1);}
static Theorem grid_vertex_east_north_transfer(void){return grid_vertex_transfer("grid-vertex-east-north-transfer",1,2);}
static Theorem grid_vertex_north_west_transfer(void){return grid_vertex_transfer("grid-vertex-north-west-transfer",2,3);}
static Theorem grid_vertex_west_south_transfer(void){return grid_vertex_transfer("grid-vertex-west-south-transfer",3,0);}
/* The four-way vertex classification uses this one-dimensional interface.
 * Keep coordinate predicates folded; only their small public definition is
 * opened explicitly to obtain order and membership facts. */
static void star_scopes(FolFold uniform[12],FolFold local[2]) {
  topology_uniform_scopes(uniform);
  fol_fold_begin(local,require_next_coordinate(topology_state));
  fol_fold_begin(local+1,require_grid_neighbor(topology_state));
}
static void star_end(FolFold uniform[12],FolFold local[2]) {
  fol_fold_end(local+1);fol_fold_end(local);topology_uniform_end(uniform);
}
static ThmBody star_statement(const char *name) {
  Symbol challenge=definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
}
/* A template can retain a named predicate or substitute its bare definition.
 * Fold the latter explicitly; both paths construct an exact kernel equation. */
static Theorem star_named(Theorem fact,Symbol op,Symbol a,Symbol b) {
  Symbol value=get_thm(fact)->y;Theorem definition=theory_node(value).definition;
  if(value==op || (definition && get_thm(definition)->f==op))
    return topology_matched(fact,term(op,a,b));
  Theorem opened=topology_opened(op,a,b);
  return logic_rewrite_reverse(topology_matched(fact,get_thm(opened)->f),opened);
}
static Theorem next_coordinate_lower_bound(void) {
  FolFold uniform[12],local[2];star_scopes(uniform,local);
  ThmBody law=star_statement("next-coordinate-lower-bound");Symbol g=law.x;
  Symbol next=require_next_coordinate(topology_state),lt=require_real_less(topology_state),le=require_real_le(topology_state),a=boolean.P0,b=boolean.P1,set=unary(boolean.P0,Y),x=unary(boolean.P1,Y);
  Theorem given=logic_assume(g),parts=logic_rewrite(logic_and_left(given),topology_opened(next,X,set)),all=logic_and_right(logic_and_right(logic_and_right(parts))),rest=logic_and_right(given);
  Theorem absent=logic_apply(fol_all_eliminate(all,x),logic_and_left(rest));
  Symbol ax=term(lt,a,x),xb=term(lt,x,b),atoms[]={ax,xb},premise=term(boolean.And,unary(boolean.Not,term(boolean.And,ax,xb)),xb),conclusion=unary(boolean.Not,ax);
  Theorem denied=logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,premise,conclusion),2,atoms)),topology_matched(bool_implications_conjoin(absent,logic_and_right(rest)),premise));
  Theorem conversion=topology_chain(proof_diagonal_congruence(boolean.Not,topology_opened(lt,a,x)),proof_equation_symm(proof_instantiate(boolean.involution,term(le,x,a),Y)));
  Theorem result=logic_rewrite(denied,conversion);star_end(uniform,local);return result;
}
static Theorem star_real_fixed(Symbol a,Theorem real) {
  Theorem rule=logic_from_truth(get_thm(real)->x,real_truth(topology_state,"real-normalize",a,a));
  return logic_apply(rule,topology_matched(real,topology_application(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem previous_coordinate_unique(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-lower-bound"));
  require_real_theorem(topology_state,real_challenge("real-le-antisymmetric"));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold uniform[12],local[2];star_scopes(uniform,local);
  Symbol next=require_next_coordinate(topology_state),b=boolean.P0,a=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1),ends[]={a,c},pairs[]={term(boolean.Pair,a,b),term(boolean.Pair,c,b)};
  ThmBody law=star_statement("previous-coordinate-unique");Symbol g=law.x;
  Theorem given=logic_assume(g),adjacent[]={logic_and_left(given),logic_and_right(given)},parts[2],orders[2];
  for(unsigned i=0;i<2;++i)parts[i]=logic_rewrite(topology_matched(adjacent[i],term(next,pairs[i],Y)),topology_opened(next,pairs[i],Y));
  for(unsigned i=0;i<2;++i) {
    Theorem member=logic_and_left(logic_and_left(logic_and_right(parts[i]))),strict=logic_and_left(logic_and_right(logic_and_right(parts[i])));
    orders[i]=topology_implication("next-coordinate-lower-bound",pairs[1-i],term(boolean.Pair,Y,ends[i]),bool_implications_conjoin(adjacent[1-i],bool_implications_conjoin(member,strict)));
  }
  Theorem equal=logic_rewrite(bool_implications_conjoin(orders[0],orders[1]),real_equation(topology_state,"real-le-antisymmetric",a,c));
  Theorem fixedA=star_real_fixed(a,logic_and_left(logic_and_left(parts[0]))),fixedC=star_real_fixed(c,logic_and_left(logic_and_left(parts[1])));
  Theorem result=topology_equal_chain(topology_equal_chain(logic_eq_symmetry(fixedA),equal),fixedC);star_end(uniform,local);return result;
}
static Theorem grid_neighbor_two_sided(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-unique"));
  require_topology_theorem(topology_state,jordan_challenge("previous-coordinate-unique"));
  FolFold uniform[12],local[2];star_scopes(uniform,local);
  Symbol neighbor=require_grid_neighbor(topology_state),a=boolean.P0,b=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1),set=unary(boolean.P0,Y),d=unary(boolean.P1,Y);
  ThmBody law=star_statement("grid-neighbor-two-sided");Symbol g=law.x;
  Theorem given=logic_assume(g),adjacent=logic_and_left(given),cases=logic_rewrite(topology_matched(logic_and_right(given),term(neighbor,term(boolean.Pair,b,d),set)),topology_opened(neighbor,term(boolean.Pair,b,d),set));
  ThmBody choices=topology_application(get_thm(cases)->y,boolean.Or);Symbol conditions[]={choices.x,choices.y};Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol h=term(boolean.And,g,conditions[i]),end=i?a:c;
    Theorem other=logic_weaken(h,i?logic_and_left(adjacent):logic_and_right(adjacent));
    Theorem selected=logic_and_right(logic_assume(h));
    selected=star_named(selected,require_next_coordinate(topology_state),i?term(boolean.Pair,d,b):term(boolean.Pair,b,d),set);
    Theorem equal=topology_implication(i?"previous-coordinate-unique":"next-coordinate-unique",term(boolean.Pair,b,term(boolean.Pair,d,end)),set,bool_implications_conjoin(selected,other));
    branches[i]=logic_or_intro(equal,eq_value(d,i?c:a),!i);
  }
  Theorem result=logic_or_cases(cases,branches[0],branches[1]);star_end(uniform,local);return result;
}
static Theorem star_rewrite(Theorem fact,Theorem equal) {
  return logic_eq_rewrite(topology_matched(fact,topology_application(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem grid_vertex_neighbors(void) {
  require_topology_theorem(topology_state,jordan_challenge("grid-neighbor-two-sided"));
  const char *deps[]={"cpx-pair-real","cpx-pair-imag","cpx-set-membership","cpx-normalize","cpx-pair-roundtrip"};
  for(unsigned i=0;i<5;++i)require_complex_theorem(topology_state,complex_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-normalize"));
  FolFold uniform[12],local[2],more[5];star_scopes(uniform,local);
  Symbol edge=require_grid_edge(topology_state),pair=require_complex_pair(topology_state),re=require_complex_real_part(topology_state),im=require_complex_imag_part(topology_state),valid=require_complex(topology_state),ops[]={edge,pair,re,im,valid};
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(more+i,ops[i]);}
  Symbol ht=boolean.P0,vt=boolean.P1,a=unary(boolean.P0,ht),b=unary(boolean.P0,unary(boolean.P1,ht)),c=unary(boolean.P1,unary(boolean.P1,ht)),d=unary(boolean.P0,vt),e=unary(boolean.P0,unary(boolean.P1,vt)),f=unary(boolean.P1,unary(boolean.P1,vt));
  Symbol grid=unary(boolean.P0,Y),p=unary(boolean.P1,Y),center=term(pair,b,e),rp=unary(re,p),ip=unary(im,p),next=require_next_coordinate(topology_state),neighbor=require_grid_neighbor(topology_state);
  ThmBody law=star_statement("grid-vertex-neighbors");Symbol g=law.x;
  Theorem given=logic_assume(g),coordinates=logic_and_left(given),axes[]={logic_and_left(coordinates),logic_and_right(coordinates)};
  Symbol grids[]={unary(boolean.P0,grid),unary(boolean.P1,grid)},firstPairs[]={term(boolean.Pair,a,b),term(boolean.Pair,d,e)};Theorem fixed[2];
  for(unsigned i=0;i<2;++i) {
    Theorem info=logic_rewrite(topology_matched(logic_and_left(axes[i]),term(next,firstPairs[i],grids[i])),topology_opened(next,firstPairs[i],grids[i]));
    fixed[i]=topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,i?"cpx-pair-imag":"cpx-pair-real",b,e)),star_real_fixed(i?e:b,logic_and_right(logic_and_left(info))));
  }
  Theorem parts=logic_rewrite(topology_matched(logic_and_right(given),term(edge,term(boolean.Pair,center,p),grid)),topology_opened(edge,term(boolean.Pair,center,p),grid));
  Theorem member=logic_and_right(logic_and_left(parts));
  Theorem type=logic_rewrite(topology_matched(member,set_in(p,require_complex_set(topology_state))),complex_equation(topology_state,"cpx-set-membership",p,p));
  Theorem normalized=logic_from_truth(g,complex_truth(topology_state,"cpx-normalize",p,p));
  normalized=logic_apply(normalized,topology_matched(type,topology_application(get_thm(normalized)->y,boolean.Impl).x));
  Theorem rebuild=logic_eq_symmetry(topology_equal_chain(topology_exact_under(g,complex_equation(topology_state,"cpx-pair-roundtrip",p,p)),normalized));
  Theorem choices=logic_and_right(parts);ThmBody alternatives=topology_application(get_thm(choices)->y,boolean.Or),target=topology_application(law.y,boolean.Or);
  Symbol conditions[]={alternatives.x,alternatives.y},targets[]={target.x,target.y},triples[]={ht,vt},ends[2][2]={{d,f},{a,c}};Theorem branches[2];
  for(unsigned horizontal=0;horizontal<2;++horizontal) {
    Symbol h=term(boolean.And,g,conditions[horizontal]),moving=horizontal?rp:ip;unsigned axis=1-horizontal;
    Theorem info=logic_and_right(logic_assume(h)),stationary=topology_equal_chain(logic_eq_symmetry(logic_and_left(info)),logic_weaken(h,fixed[horizontal]));
    Theorem adjacent=logic_and_right(logic_and_right(info));
    Symbol pattern=term(neighbor,term(boolean.Pair,context.Bvar0,ctx_lift(moving)),ctx_lift(grids[axis]));
    adjacent=star_rewrite(adjacent,fol_predicate_congruence(logic_weaken(h,fixed[axis]),pattern));
    Theorem sides=topology_implication("grid-neighbor-two-sided",triples[axis],term(boolean.Pair,grids[axis],moving),bool_implications_conjoin(logic_weaken(h,axes[axis]),adjacent));
    ThmBody split=topology_application(get_thm(sides)->y,boolean.Or);Symbol splitConditions[]={split.x,split.y};Theorem cases[2];
    for(unsigned end=0;end<2;++end) {
      Symbol k=term(boolean.And,h,splitConditions[end]);Theorem vary=logic_and_right(logic_assume(k)),stay=logic_weaken(k,stationary);
      Theorem realPart=horizontal?vary:stay,imagPart=horizontal?stay:vary;
      ThmBody er=topology_application(get_thm(realPart)->y,equality_axioms.Eq);
      Theorem image=topology_equal_chain(topology_guarded_argument(pair,realPart,ip,false),topology_guarded_argument(pair,imagPart,er.y,true));
      Theorem value=topology_equal_chain(logic_weaken(k,rebuild),image);
      Symbol other=horizontal?term(pair,ends[horizontal][1-end],e):term(pair,b,ends[horizontal][1-end]);
      cases[end]=logic_or_intro(value,eq_value(p,other),end!=0);
    }
    Theorem side=logic_or_cases(sides,cases[0],cases[1]);
    branches[horizontal]=logic_or_intro(topology_matched(side,targets[horizontal]),targets[1-horizontal],horizontal!=0);
  }
  Theorem result=logic_or_cases(choices,branches[0],branches[1]);
  for(int i=4;i>=0;--i)fol_fold_end(more+i);
  star_end(uniform,local);return result;
}
/* Closed spans through an interior point cannot merely meet at an endpoint. */
static Theorem next_coordinate_interior_overlap(void) {
  require_topology_theorem(topology_state,jordan_challenge("next-coordinate-overlap"));
  FolFold uniform[12],local[2],intervalFold;star_scopes(uniform,local);
  Symbol interval=require_real_interval(topology_state);fol_fold_begin(&intervalFold,interval);
  Symbol first=boolean.P0,second=boolean.P1,a=unary(boolean.P0,first),b=unary(boolean.P1,first),c=unary(boolean.P0,second),d=unary(boolean.P1,second),t=unary(boolean.P1,Y);
  ThmBody law=star_statement("next-coordinate-interior-overlap");Symbol g=law.x;
  Theorem given=logic_assume(g),adjacent=logic_and_left(given),rest=logic_and_right(given),strict=logic_and_left(rest),member=logic_and_right(rest);
  Theorem rangeLaw=topology_interval_member(t,c,d),range=logic_rewrite(topology_matched(member,get_thm(rangeLaw)->out),rangeLaw);
  Theorem closed=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(range),bool_implications_conjoin(topology_strict_to_weak(a,t,logic_and_left(strict)),topology_strict_to_weak(t,b,logic_and_right(strict)))),topology_interval_member(t,a,b));
  Theorem overlap=topology_implication("next-coordinate-overlap",X,Y,bool_implications_conjoin(adjacent,bool_implications_conjoin(closed,member)));
  Theorem notA=logic_rewrite(topology_strict_unequal(a,t,logic_and_left(strict)),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,t)));
  Theorem notB=topology_strict_unequal(t,b,logic_and_right(strict));
  Symbol disjunction=get_thm(overlap)->y;ThmBody alternatives=topology_application(disjunction,boolean.Or),touch=topology_application(alternatives.y,boolean.And);
  Symbol atoms[]={alternatives.x,eq_value(t,a),eq_value(t,b),touch.y},denials=term(boolean.And,unary(boolean.Not,atoms[1]),unary(boolean.Not,atoms[2])),condition=term(boolean.And,disjunction,denials);
  Theorem matching=logic_apply(logic_from_truth(g,boolean_tautology(term(boolean.Impl,condition,alternatives.x),4,atoms)),bool_implications_conjoin(overlap,bool_implications_conjoin(notA,notB)));
  Theorem result=logic_eq_congruence(boolean.Pair,logic_and_left(matching),logic_and_right(matching));
  fol_fold_end(&intervalFold);star_end(uniform,local);return result;
}

/* A span through a grid coordinate is one of its two adjacent spans. */
static Theorem next_coordinate_at_grid_point(void) {
  const char *deps[]={"next-coordinate-interval","next-coordinate-unique","previous-coordinate-unique"};
  for(unsigned i=0;i<3;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  FolFold uniform[12],local[2],intervalFold;star_scopes(uniform,local);fol_fold_begin(&intervalFold,require_real_interval(topology_state));
  Symbol a=boolean.P0,b=unary(boolean.P0,boolean.P1),c=unary(boolean.P1,boolean.P1),set=unary(boolean.P0,Y),other=unary(boolean.P1,Y),u=unary(boolean.P0,other),v=unary(boolean.P1,other),next=require_next_coordinate(topology_state),canonical=term(boolean.Pair,u,v);
  Symbol spans[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)},targets[]={eq_value(canonical,spans[0]),eq_value(canonical,spans[1])};
  ThmBody law=star_statement("next-coordinate-at-grid-point");Symbol g=law.x;
  Theorem given=logic_assume(g),coordinate=logic_and_left(given),rest=logic_and_right(given),adjacent=logic_and_left(rest),member=logic_and_right(rest);
  Theorem left=logic_and_left(coordinate),right=logic_and_right(coordinate),parts=logic_rewrite(topology_matched(left,term(next,spans[0],set)),topology_opened(next,spans[0],set));
  Theorem bm=logic_and_right(logic_and_left(logic_and_right(parts)));
  Theorem positions=topology_implication("next-coordinate-interval",other,term(boolean.Pair,set,b),bool_implications_conjoin(adjacent,bool_implications_conjoin(bm,member)));
  Theorem repack=topology_chain(topology_opened(next,other,set),proof_symm(topology_opened(next,canonical,set)));
  Theorem canonicalAdjacent=logic_rewrite(topology_matched(adjacent,get_thm(repack)->out),repack);
  Symbol conditions[]={eq_value(b,u),eq_value(b,v)};Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol h=term(boolean.And,g,conditions[i]);Theorem same=logic_eq_symmetry(logic_and_right(logic_assume(h)));
    Theorem pairChange=topology_guarded_argument(boolean.Pair,same,i?u:v,i!=0),change=topology_guarded_argument(next,pairChange,set,false);
    Theorem selected=logic_eq_rewrite(topology_matched(logic_weaken(h,canonicalAdjacent),topology_application(get_thm(change)->y,equality_axioms.Eq).x),change);
    Theorem equal=topology_implication(i?"previous-coordinate-unique":"next-coordinate-unique",term(boolean.Pair,b,term(boolean.Pair,i?u:v,i?a:c)),set,bool_implications_conjoin(selected,logic_weaken(h,i?left:right)));
    Theorem pair=logic_eq_congruence(boolean.Pair,i?equal:same,i?same:equal);
    branches[i]=logic_or_intro(pair,targets[i],!i);
  }
  Theorem result=logic_or_cases(positions,branches[0],branches[1]);
  fol_fold_end(&intervalFold);star_end(uniform,local);return result;
}

/* The exact two-cell characterization consumed by boundary labels. The point
 * may be any real interior coordinate of the edge, not just its midpoint. */
static Theorem edge_cell_classification(bool vertical,const char *name) {
  const char *deps[]={"next-coordinate-interior-overlap","next-coordinate-at-grid-point","closed-rectangle-coordinates","grid-cell-record-geometry"};
  for(unsigned i=0;i<4;++i)require_topology_theorem(topology_state,jordan_challenge(deps[i]));
  require_real_theorem(topology_state,real_challenge("real-le-linear"));
  FolFold uniform[12],local[2],folds[6];star_scopes(uniform,local);
  Symbol cell=require_grid_cell(topology_state),closed=require_closed_rectangle(topology_state),pair=require_complex_pair(topology_state),record=require_grid_cell_record(topology_state),interval=require_real_interval(topology_state),real=require_real(topology_state),next=require_next_coordinate(topology_state),ops[]={cell,closed,pair,record,interval,real};
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol triple=boolean.P0,span=unary(boolean.P0,boolean.P1),t=unary(boolean.P1,boolean.P1),a=unary(boolean.P0,triple),b=unary(boolean.P0,unary(boolean.P1,triple)),c=unary(boolean.P1,unary(boolean.P1,triple)),d=unary(boolean.P0,span),e=unary(boolean.P1,span);
  Symbol grid=unary(boolean.P0,Y),other=unary(boolean.P1,Y),normalSet=unary(vertical?boolean.P0:boolean.P1,grid),varyingSet=unary(vertical?boolean.P1:boolean.P0,grid),normalSpan=unary(vertical?boolean.P0:boolean.P1,other),varyingSpan=unary(vertical?boolean.P1:boolean.P0,other);
  Symbol actualPoint=term(pair,vertical?b:t,vertical?t:b),normalSpans[]={term(boolean.Pair,a,b),term(boolean.Pair,b,c)},canonicalSpan=term(boolean.Pair,d,e),candidates[2];
  for(unsigned i=0;i<2;++i)candidates[i]=term(boolean.Pair,vertical?normalSpans[i]:canonicalSpan,vertical?canonicalSpan:normalSpans[i]);
  ThmBody law=star_statement(name),equation=topology_application(law.y,equality_axioms.Eq);Symbol g=law.x,h=term(boolean.And,g,equation.x);
  Theorem given=logic_assume(g),coords=logic_and_left(given),normal=logic_and_left(coords),varying=logic_and_right(coords),rest=logic_and_right(given),types=logic_and_left(rest),otherCell=logic_and_right(rest),tReal=logic_and_left(types),strict=logic_and_right(types);
  Theorem cellParts=logic_rewrite(topology_matched(otherCell,term(cell,other,grid)),topology_opened(cell,other,grid)),otherNormal=vertical?logic_and_left(cellParts):logic_and_right(cellParts),otherVarying=vertical?logic_and_right(cellParts):logic_and_left(cellParts);
  Theorem nextParts=logic_rewrite(topology_matched(logic_and_left(normal),term(next,normalSpans[0],normalSet)),topology_opened(next,normalSpans[0],normalSet)),bReal=logic_and_right(logic_and_left(nextParts));
  Theorem rectangleLaw=topology_exact_truth(topology_truth("closed-rectangle-coordinates",term(boolean.Pair,vertical?b:t,vertical?t:b),other));
  Theorem bounds=logic_rewrite(topology_matched(logic_and_right(logic_assume(h)),get_thm(rectangleLaw)->out),rectangleLaw),normalBounds=vertical?logic_and_left(bounds):logic_and_right(bounds),varyingBounds=vertical?logic_and_right(bounds):logic_and_left(bounds);
  Theorem normalInterval=topology_interval_member(b,unary(boolean.P0,normalSpan),unary(boolean.P1,normalSpan));
  Theorem varyingInterval=topology_interval_member(t,unary(boolean.P0,varyingSpan),unary(boolean.P1,varyingSpan));
  Theorem normalMember=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_weaken(h,bReal),normalBounds),get_thm(normalInterval)->f),normalInterval);
  Theorem varyingMember=logic_rewrite_reverse(topology_matched(bool_implications_conjoin(logic_weaken(h,tReal),varyingBounds),get_thm(varyingInterval)->f),varyingInterval);
  Theorem alternatives=topology_implication("next-coordinate-at-grid-point",triple,term(boolean.Pair,normalSet,normalSpan),bool_implications_conjoin(logic_weaken(h,normal),bool_implications_conjoin(logic_weaken(h,otherNormal),normalMember)));
  Theorem sameSpan=topology_implication("next-coordinate-interior-overlap",term(boolean.Pair,span,varyingSpan),term(boolean.Pair,varyingSet,t),bool_implications_conjoin(bool_implications_conjoin(logic_weaken(h,varying),logic_weaken(h,otherVarying)),bool_implications_conjoin(logic_weaken(h,strict),varyingMember)));
  sameSpan=logic_eq_symmetry(sameSpan);
  ThmBody options=topology_application(get_thm(alternatives)->y,boolean.Or);Symbol choices[]={options.x,options.y},targets[]={eq_value(unary(record,other),candidates[0]),eq_value(unary(record,other),candidates[1])};Theorem branches[2];
  Theorem recordDef=topology_opened(record,other,other);
  for(unsigned i=0;i<2;++i){
    Symbol k=term(boolean.And,h,choices[i]);Theorem selected=logic_and_right(logic_assume(k)),varyingEqual=logic_weaken(k,sameSpan);
    Theorem paired=logic_eq_congruence(boolean.Pair,vertical?selected:varyingEqual,vertical?varyingEqual:selected);
    paired=topology_equal_chain(topology_exact_under(k,recordDef),paired);
    branches[i]=logic_or_intro(topology_matched(paired,targets[i]),targets[1-i],i!=0);
  }
  Theorem forward=logic_curry(topology_matched(logic_or_cases(alternatives,branches[0],branches[1]),equation.y));
  /* Conversely, each of the two explicit rectangles contains the point. */
  Symbol reverseGuard=term(boolean.And,g,equation.y),le=require_real_le(topology_state);
  Theorem reflexive=topology_chain(real_truth(topology_state,"real-le-linear",b,b),bool_or_idempotent(term(le,b,b)));
  Theorem endpointBounds[2];
  for(unsigned i=0;i<2;++i){
    Theorem adjacency=i?logic_and_right(normal):logic_and_left(normal);
    Theorem parts=fol_rewrite(adjacency,topology_opened(next,normalSpans[i],normalSet));
    Theorem order=topology_strict_to_weak(i?b:a,i?c:b,logic_and_left(logic_and_right(logic_and_right(parts))));
    endpointBounds[i]=i?bool_implications_conjoin(logic_from_truth(g,reflexive),order):bool_implications_conjoin(order,logic_from_truth(g,reflexive));
  }
  Theorem tangentBounds=bool_implications_conjoin(topology_strict_to_weak(d,t,logic_and_left(strict)),topology_strict_to_weak(t,e,logic_and_right(strict)));
  Theorem geometry=logic_and_left(logic_from_truth(g,topology_truth("grid-cell-record-geometry",other,other)));
  for(unsigned i=0;i<2;++i){
    Symbol k=term(boolean.And,reverseGuard,targets[i]);Theorem selected=logic_and_right(logic_assume(k));
    Theorem canonicalBounds=bool_implications_conjoin(vertical?endpointBounds[i]:tangentBounds,vertical?tangentBounds:endpointBounds[i]);
    Theorem rule=topology_exact_truth(topology_truth("closed-rectangle-coordinates",term(boolean.Pair,vertical?b:t,vertical?t:b),candidates[i]));
    Theorem member=fol_rewrite_reverse(logic_weaken(k,canonicalBounds),rule);
    Symbol rectangleBody=term(closed,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
    Theorem changed=fol_object_congruence(selected,rectangleBody);
    changed=topology_equal_chain(logic_eq_symmetry(logic_weaken(k,geometry)),changed);
    Theorem membership=topology_guarded_argument(sets.In,changed,actualPoint,true);
    branches[i]=topology_matched(star_rewrite(member,logic_eq_symmetry(membership)),equation.x);
  }
  Theorem backward=logic_curry(topology_matched(logic_or_cases(topology_matched(logic_and_right(logic_assume(reverseGuard)),term(boolean.Or,targets[0],targets[1])),branches[0],branches[1]),equation.x));
  Theorem result=logic_equivalence(forward,backward);
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  star_end(uniform,local);return result;
}
static Theorem vertical_edge_cell_classification(void){return edge_cell_classification(true,"vertical-edge-cell-classification");}
static Theorem horizontal_edge_cell_classification(void){return edge_cell_classification(false,"horizontal-edge-cell-classification");}

TopologyDerivation topology_vertex_sides_derivation(const char *name) {
  if(!strcmp(name,"grid-vertex-south-north-transfer"))return grid_vertex_south_north_transfer;
  if(!strcmp(name,"grid-vertex-east-west-transfer"))return grid_vertex_east_west_transfer;
  if(!strcmp(name,"grid-vertex-south-east-transfer"))return grid_vertex_south_east_transfer;
  if(!strcmp(name,"grid-vertex-east-north-transfer"))return grid_vertex_east_north_transfer;
  if(!strcmp(name,"grid-vertex-north-west-transfer"))return grid_vertex_north_west_transfer;
  if(!strcmp(name,"grid-vertex-west-south-transfer"))return grid_vertex_west_south_transfer;
  if(!strcmp(name,"vertical-edge-cell-classification"))return vertical_edge_cell_classification;
  if(!strcmp(name,"horizontal-edge-cell-classification"))return horizontal_edge_cell_classification;
  if(!strcmp(name,"next-coordinate-interior-overlap"))return next_coordinate_interior_overlap;
  if(!strcmp(name,"next-coordinate-at-grid-point"))return next_coordinate_at_grid_point;
  if(!strcmp(name,"grid-vertex-neighbors"))return grid_vertex_neighbors;
  if(!strcmp(name,"next-coordinate-lower-bound"))return next_coordinate_lower_bound;
  if(!strcmp(name,"previous-coordinate-unique"))return previous_coordinate_unique;
  if(!strcmp(name,"grid-neighbor-two-sided"))return grid_neighbor_two_sided;
  if(!strcmp(name,"grid-vertex-south-north-components"))return grid_vertex_south_north_components;
  if(!strcmp(name,"grid-vertex-east-west-components"))return grid_vertex_east_west_components;
  if(!strcmp(name,"grid-vertex-south-east-components"))return grid_vertex_south_east_components;
  if(!strcmp(name,"grid-vertex-east-north-components"))return grid_vertex_east_north_components;
  if(!strcmp(name,"grid-vertex-north-west-components"))return grid_vertex_north_west_components;
  if(!strcmp(name,"grid-vertex-west-south-components"))return grid_vertex_west_south_components;
  return NULL;
}
