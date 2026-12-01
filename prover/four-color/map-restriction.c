#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/functions.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/walkup.h"
#include "definitions/graphs.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

enum { EDGE, NODE, FACE };

typedef struct {
  DefinitionState *s;
  Symbol map,guard,darts,graph[3],selector[3],at,closed;
  Theorem valid,finite,function[3],domain[3],permutation[3];
} MapFields;

typedef struct {
  MapFields source;
  Symbol subset,map,graph[3],op;
  Theorem on,inside,closed[3];
} Restriction;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}

static Theorem truth(Symbol g,Theorem rule){return logic_from_truth(g,proof_equation(rule));}
static Theorem exact(Symbol g,Theorem proof){return truth(g,eq_introduce(proof));}

static Theorem chain(Theorem a,Theorem b){
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(left.y,right.y)));
}

static Theorem rewrite(Theorem proof,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem apply(Theorem rule,Theorem input){
  return logic_apply(rule,fol_align_conclusion(input,view(get_thm(rule)->y,boolean.Impl).x));
}

static Theorem open_fact(Theorem input,Theorem definition){
  return fol_rewrite(fol_align_conclusion(input,get_thm(definition)->out),definition);
}

static Theorem fact(DefinitionState *s,const char *name,Symbol m,Symbol x,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,m,x));
}

static void split_three(Theorem proof,Theorem out[3]){
  out[EDGE]=logic_and_left(proof);
  Theorem rest=logic_and_right(proof);
  out[NODE]=logic_and_left(rest);out[FACE]=logic_and_right(rest);
}

static Theorem join_three(const Theorem parts[3]){
  return bool_implications_conjoin(parts[EDGE],bool_implications_conjoin(parts[NODE],parts[FACE]));
}

static Symbol at(const MapFields *m,Symbol graph,Symbol x){return term(m->at,graph,x);}

static Theorem member_of_subset(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset));
  return apply(rule,member);
}

static Theorem member_set(Symbol x,Theorem member,Theorem eq){
  Symbol g=get_thm(member)->x;
  return rewrite(member,fol_object_congruence(logic_weaken(g,eq),set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem member_point(Symbol set,Theorem member,Theorem eq){
  Symbol g=get_thm(member)->x;
  return rewrite(member,fol_object_congruence(logic_weaken(g,eq),set_in(context.Bvar0,ctx_lift(set))));
}

static MapFields map_fields(DefinitionState *s,Symbol map,Theorem valid){
  Symbol g=get_thm(valid)->x,d=unary(require_map_darts(s),map);
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  MapFields v={.s=s,.map=map,.guard=g,.darts=d,.at=require_graph_apply(s),.closed=require_closed_under(s),.valid=valid};
  Theorem permutations=fact(s,"map-permutations",map,Y,g);
  v.finite=logic_and_left(permutations);
  split_three(logic_and_right(permutations),v.permutation);
  for(unsigned i=0;i<3;++i){
    Symbol p=unary(selectors[i],map);
    v.graph[i]=p;v.selector[i]=selectors[i];
    Theorem def=opened(require_permutation_on(s),d,p);
    Theorem parts=open_fact(v.permutation[i],def);
    Theorem injective=fol_align_conclusion(logic_and_left(parts),fun_injective(p));
    v.function[i]=logic_and_left(injective);
    v.domain[i]=fol_align_conclusion(logic_and_left(logic_and_right(parts)),eq_value(fun_domain(p),d));
  }
  return v;
}

static Restriction restriction(DefinitionState *s,Symbol map,Symbol a,Theorem on){
  Symbol op=require_map_restriction(s);
  Theorem def=opened(require_map_restriction_on(s),map,a),data=open_fact(on,def);
  Theorem remaining=logic_and_right(data);
  Restriction v={.source=map_fields(s,map,logic_and_left(data)),.subset=a,.map=term(op,map,a),.op=op,
    .on=on,.inside=logic_and_left(remaining)};
  Theorem closed=opened(require_map_closed(s),map,a);
  split_three(open_fact(logic_and_right(remaining),closed),v.closed);
  Symbol restrictGraph=require_graph_restrict(s);
  for(unsigned i=0;i<3;++i)v.graph[i]=term(restrictGraph,v.source.graph[i],a);
  return v;
}

static Theorem old_value_in(const Restriction *r,unsigned field,Symbol x,Theorem member){
  const MapFields *m=&r->source;
  Symbol g=get_thm(member)->x,p=m->graph[field];
  Theorem def=opened(m->closed,r->subset,p);
  Theorem rule=open_fact(logic_weaken(g,r->closed[field]),def);
  return fol_align_conclusion(apply(fol_all_eliminate(rule,x),member),set_in(at(m,p,x),r->subset));
}

static Theorem restrict_value(const Restriction *r,unsigned field,Symbol x,Theorem member){
  const MapFields *m=&r->source;
  Symbol g=get_thm(member)->x,p=m->graph[field],a=r->subset;
  Theorem old=member_of_subset(x,a,m->darts,r->inside,member);
  Theorem domain=member_set(x,old,logic_eq_symmetry(m->domain[field]));
  Theorem need=bool_implications_conjoin(logic_weaken(g,m->function[field]),bool_implications_conjoin(domain,member));
  Theorem value=apply(truth(g,fun_restrict_value(p,a,x)),need);
  FolFold raw;fol_unfold_begin(&raw,m->at);
  Theorem result=fol_align_conclusion(value,eq_value(at(m,r->graph[field],x),at(m,p,x)));
  fol_fold_end(&raw);
  return result;
}

static Theorem restricted_endofunction(const Restriction *r,unsigned field){
  const MapFields *m=&r->source;
  Symbol g=m->guard,a=r->subset,p=m->graph[field],q=r->graph[field];
  Theorem rawFn=apply(truth(g,fun_restrict_function(p,a)),m->function[field]);
  Theorem fn=fol_align_conclusion(rawFn,unary(require_function(m->s),q));
  Theorem move=fol_object_congruence(logic_eq_symmetry(m->domain[field]),set_subset(ctx_lift(a),context.Bvar0));
  Theorem inside=rewrite(r->inside,move);
  Theorem rawDomain=apply(truth(g,fun_restrict_domain_exact(p,a)),inside);
  Theorem domain=fol_align_conclusion(rawDomain,eq_value(unary(require_function_domain(m->s),q),a));
  Theorem def=opened(m->closed,a,q);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),h=both(g,set_in(x,a));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem current=old_value_in(r,field,x,in);
  Theorem equal=restrict_value(r,field,x,in);
  Theorem preserved=member_point(a,current,logic_eq_symmetry(equal));
  Theorem closed=fol_rewrite_reverse(fol_all_intro(all,logic_curry(preserved)),def);
  return bool_implications_conjoin(fn,bool_implications_conjoin(domain,closed));
}

static Theorem restricted_product(const Restriction *r,Symbol all){
  const MapFields *m=&r->source;
  Symbol g=m->guard,a=r->subset,x=fol_witness(all,false),h=both(g,set_in(x,a));
  Symbol e=at(m,m->graph[EDGE],x),f=at(m,m->graph[FACE],e);
  Theorem xIn=logic_and_right(logic_assume(h));
  Theorem eIn=old_value_in(r,EDGE,x,xIn),fIn=old_value_in(r,FACE,e,eIn);
  Theorem eEq=restrict_value(r,EDGE,x,xIn),fEq=restrict_value(r,FACE,e,eIn),nEq=restrict_value(r,NODE,f,fIn);
  Symbol b=context.Bvar0;
  Theorem faces=fol_object_congruence(eEq,at(m,ctx_lift(r->graph[FACE]),b));
  faces=chain(faces,fEq);
  Theorem nodes=fol_object_congruence(faces,at(m,ctx_lift(r->graph[NODE]),b));
  nodes=chain(nodes,nEq);
  Theorem inOld=member_of_subset(x,a,m->darts,r->inside,xIn);
  Theorem input=bool_implications_conjoin(logic_weaken(h,m->valid),inOld);
  Theorem product=logic_and_left(apply(fact(m->s,"map-rotation-products",m->map,x,h),input));
  return fol_all_intro(all,logic_curry(chain(nodes,product)));
}

static Theorem restriction_valid(const Restriction *r){
  const MapFields *m=&r->source;
  Symbol g=m->guard,a=r->subset;
  Theorem def=opened(r->op,m->map,a);
  Symbol raw=get_thm(def)->f;
  Theorem rule=fact(m->s,"map-from-functions",raw,Y,g);
  Symbol all=view(get_thm(rule)->y,boolean.Impl).x;
  for(unsigned i=0;i<4;++i)all=view(all,boolean.And).y;
  Theorem finite=apply(truth(g,cardinal_truth(m->s,"finite-subset",a,m->darts)),
    bool_implications_conjoin(m->finite,r->inside));
  Theorem input=restricted_product(r,all);
  const unsigned order[]={NODE,FACE,EDGE};
  for(unsigned i=0;i<3;++i)input=bool_implications_conjoin(restricted_endofunction(r,order[i]),input);
  Theorem validRaw=apply(rule,bool_implications_conjoin(finite,input));
  Symbol validOp=require_is_finite_map(m->s);
  Theorem valid=fol_rewrite_reverse(validRaw,proof_diagonal_congruence(validOp,def));
  Theorem normal=apply(fact(m->s,"to-finite-map-identity",r->map,Y,g),valid);
  normal=chain(normal,exact(g,def));
  Theorem darts=four_color_raw_map_field(m->s,require_map_darts(m->s),r->map,a,normal),fields[3];
  for(unsigned i=0;i<3;++i)fields[i]=four_color_raw_map_field(m->s,m->selector[i],r->map,r->graph[i],normal);
  return bool_implications_conjoin(valid,bool_implications_conjoin(darts,join_three(fields)));
}

static Theorem restriction_values(const Restriction *r,Symbol x,Theorem member){
  const MapFields *m=&r->source;
  Symbol g=m->guard,a=r->subset;
  Theorem known=apply(fact(m->s,"map-restriction-valid",m->map,a,g),r->on);
  Theorem fields[3];split_three(logic_and_right(logic_and_right(known)),fields);
  for(unsigned i=0;i<3;++i){
    Theorem place=fol_object_congruence(fields[i],at(m,context.Bvar0,ctx_lift(x)));
    fields[i]=chain(place,restrict_value(r,i,x,member));
  }
  return join_three(fields);
}

#include "map-restriction-walkup.inc"

static Theorem orbits_agree(const Restriction *r,const MapFields *next,Theorem carrier,
                            unsigned field,Symbol x,Theorem member){
  const MapFields *old=&r->source;
  DefinitionState *s=old->s;
  Symbol g=old->guard,a=r->subset,operation=require_finite_orbit(s);
  const MapFields *maps[]={old,next};
  Symbol space[2],orbit[2];
  Theorem bounds[2],root[2],closed[2];
  Theorem members[]={member_of_subset(x,a,old->darts,r->inside,member),
    member_set(x,member,logic_eq_symmetry(carrier))};
  for(unsigned i=0;i<2;++i){
    const MapFields *m=maps[i];
    space[i]=pair(m->darts,m->graph[field]);orbit[i]=term(operation,space[i],x);
    root[i]=apply(fact(s,"orbit-self",space[i],x,g),members[i]);
    Theorem closedCarrier[3];
    Theorem law=fact(s,"map-closed-carrier",m->map,Y,g);
    split_three(open_fact(law,opened(require_map_closed(s),m->map,m->darts)),closedCarrier);
    closed[i]=apply(fact(s,"orbit-closed",space[i],x,g),closedCarrier[field]);
  }
  Theorem support=bool_implications_conjoin(r->inside,bool_implications_conjoin(member,r->closed[field]));
  bounds[0]=apply(fact(s,"orbit-least",space[0],pair(x,a),g),support);
  bounds[1]=fact(s,"orbit-subset",space[1],x,g);
  Symbol b=context.Bvar0;
  Theorem subsetA=fol_object_congruence(carrier,set_subset(ctx_lift(orbit[1]),b));
  bounds[1]=rewrite(bounds[1],subsetA);

  Theorem inclusion[2];
  for(unsigned i=0;i<2;++i){
    unsigned j=1-i;
    const MapFields *source=maps[i],*target=maps[j];
    Theorem def=opened(old->closed,orbit[i],target->graph[field]);
    Symbol all=get_thm(def)->f,y=fol_witness(all,false),h=both(g,set_in(y,orbit[i]));
    Theorem yin=logic_and_right(logic_assume(h));
    Theorem inA=member_of_subset(y,orbit[i],a,bounds[i],yin);
    Theorem current=open_fact(logic_weaken(h,closed[i]),opened(old->closed,orbit[i],source->graph[field]));
    Theorem preserve=apply(fol_all_eliminate(current,y),yin);
    Theorem need=bool_implications_conjoin(logic_weaken(h,r->on),inA),values[3];
    Theorem law=fact(s,"map-restriction-values",pair(old->map,a),y,h);
    split_three(apply(law,need),values);
    Theorem moved=member_point(orbit[i],preserve,i==0?logic_eq_symmetry(values[field]):values[field]);
    Theorem row=fol_align_conclusion(moved,set_in(at(old,target->graph[field],y),orbit[i]));
    Theorem transported=fol_rewrite_reverse(fol_all_intro(all,logic_curry(row)),def);
    Theorem subset;
    if(j==0)subset=apply(truth(g,set_subset_transitive(orbit[i],a,old->darts)),
      bool_implications_conjoin(bounds[i],r->inside));
    else subset=rewrite(bounds[i],fol_object_congruence(logic_eq_symmetry(carrier),set_subset(ctx_lift(orbit[i]),b)));
    Theorem input=bool_implications_conjoin(subset,bool_implications_conjoin(root[i],transported));
    inclusion[i]=apply(fact(s,"orbit-least",space[j],pair(x,orbit[i]),g),input);
  }
  return fol_rewrite(bool_implications_conjoin(inclusion[0],inclusion[1]),set_extensionality(orbit[1],orbit[0]));
}

static Theorem restriction_orbits(const Restriction *r,Symbol x,Theorem member){
  const MapFields *m=&r->source;
  Theorem valid=apply(fact(m->s,"map-restriction-valid",m->map,r->subset,m->guard),r->on);
  MapFields next=map_fields(m->s,r->map,logic_and_left(valid));
  Theorem carrier=logic_and_left(logic_and_right(valid)),same[3];
  for(unsigned i=0;i<3;++i)same[i]=orbits_agree(r,&next,carrier,i,x,member);
  return join_three(same);
}

#include "map-restriction-planar.inc"
#include "map-restriction-eligible.inc"
#include "map-component-coloring.inc"

Theorem four_color_map_restriction(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool values=!strcmp(name,"map-restriction-values"),walkup=!strcmp(name,"map-restriction-walkup");
  bool orbits=!strcmp(name,"map-restriction-orbits");
  bool planar=!strcmp(name,"map-restriction-planar");
  bool eligible=!strcmp(name,"map-restriction-eligible"),smaller=!strcmp(name,"map-restriction-component-smaller");
  bool coloring=!strcmp(name,"map-colorable-components"),minimal=!strcmp(name,"map-minimal-connected");
  (void)four_color_finitary_fact(s,"map-permutations",X,Y);
  if(values)(void)four_color_finitary_fact(s,"map-restriction-valid",X,Y);
  else if(orbits){
    const char *const rules[]={"map-restriction-valid","map-restriction-values","map-closed-carrier",
      "orbit-self","orbit-least","orbit-subset","orbit-closed"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  }
  else if(planar){
    const char *const rules[]={"map-restriction-valid","map-restriction-walkup","to-finite-map-identity",
      "map-walkup-e-planar","map-walkup-e-dart-count","map-same-fields-planar"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    (void)fun_restrict_full(X);(void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
    (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
    (void)require_set_theory_theorem(s,set_theory_challenge("successor-membership"));
  }
  else if(eligible){
    const char *const rules[]={"map-restriction-valid","map-restriction-values","map-restriction-orbits",
      "map-restriction-planar"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  }
  else if(smaller){
    const char *const rules[]={"component-subset","component-closed","map-restriction-valid","map-restriction-eligible"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)cardinal_truth(s,"finite-proper-subset-cardinality",X,Y);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
  }
  else if(coloring){
    const char *const rules[]={"component-subset","component-closed","component-self","component-equal",
      "map-restriction-valid","map-restriction-values"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    (void)fun_graph_value(s,X,Y,X);
  }
  else if(minimal){
    const char *const rules[]={"map-colorable-components","component-family-singleton","map-counterexample-valid",
      "map-restriction-component-smaller","map-empty-carrier-colorable"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    (void)cardinal_truth(s,"finite-singleton",X,Y);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
    (void)cardinal_truth(s,"cardinality-singleton",X,Y);
  }
  else if(walkup){
    const char *const rules[]={"to-finite-map-identity","map-walkup-e-valid","map-walkup-e-closed-subset",
      "map-walkup-e-normalized-values","delete-dart-carrier-member"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    (void)fun_restrict_equal(X,Y,X);
  }
  else{
    const char *const rules[]={"map-from-functions","map-rotation-products","to-finite-map-identity"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)fun_restrict_domain_exact(X,Y);(void)fun_restrict_function(X,Y);
  }
  if(values||(!walkup&&!orbits&&!planar&&!eligible&&!smaller&&!coloring&&!minimal))(void)fun_restrict_value(X,Y,X);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_map_restriction(s),0,2},{require_map_restriction_on(s),0,2},{require_permutation_on(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_finite(s),0,1},
    {require_map_walkup_edge(s),0,2},{require_delete_dart_carrier(s),0,2},{require_finite_orbit(s),0,2},
    {require_map_planar(s),0,1},{require_nat_cardinality(s),0,1},{require_map_component(s),0,2},
    {require_map_eligible(s),0,1},{require_map_bridgeless(s),0,1},{require_map_plain(s),0,1},
    {require_map_precubic(s),0,1},{require_natural(s),0,1},{require_successor(s),0,1},
    {require_map_component_color_choice(s),0,2},{require_map_coloring(s),0,2},{require_map_colorable(s),0,1},
    {require_map_minimal_counterexample(s),0,1},{require_to_four_color(s),0,1},{require_function_graph(s),2,2},
    {require_map_components(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),result;
  if(planar)result=restriction_planar(s,given);
  else if(coloring)result=colorable_components(s,given);
  else if(minimal)result=minimal_connected(s,given);
  else if(eligible){
    Restriction r=restriction(s,X,Y,logic_and_left(given));
    result=restriction_eligible(&r,logic_and_right(given));
  }else if(smaller)result=smaller_component_restriction(s,given);
  else if(walkup){
    Restriction r=restriction(s,p0(X),p1(X),logic_and_left(given));
    Theorem tests=logic_and_right(given);
    result=restriction_walkup(&r,Y,logic_and_left(tests),logic_and_right(tests));
  }else if(values||orbits){
    Restriction r=restriction(s,p0(X),p1(X),logic_and_left(given));
    result=orbits?restriction_orbits(&r,Y,logic_and_right(given)):restriction_values(&r,Y,logic_and_right(given));
  }else{
    Restriction r=restriction(s,X,Y,given);
    result=restriction_valid(&r);
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
