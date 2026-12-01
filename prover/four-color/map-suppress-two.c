#include "walkup-proof.h"
#include "color-bits.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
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
  Symbol g,map,darts,graph[3],selector[3],at;
  Theorem valid;
} MapView;

typedef struct {
  MapView before,after;
  Symbol cut,survivors;
  Theorem oldMember,rawMember,carrier,fields,shape;
} EdgeCut;

typedef struct {
  DefinitionState *s;
  Symbol g,x,z,out,drop,op;
  EdgeCut cut[2];
  Theorem on,plain,nz,distinct;
} Suppression;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}

static Theorem truth(Symbol g,Theorem proof){return logic_from_truth(g,proof_equation(proof));}
static Theorem exact(Symbol g,Theorem proof){return truth(g,eq_introduce(proof));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}

static Theorem apply(Theorem rule,Theorem input){
  return logic_apply(rule,fol_align_conclusion(input,view(get_thm(rule)->y,boolean.Impl).x));
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem proof,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem open_fact(Theorem proof,Theorem def){return fol_rewrite(fol_align_conclusion(proof,get_thm(def)->out),def);}

static Theorem reject(Symbol test,Theorem impossible){
  return fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contradict(Theorem positive,Theorem negative,Symbol out){
  return logic_contradiction(positive,fol_align_conclusion(negative,neg(get_thm(positive)->y)),out);
}

static Theorem cases(Symbol g,Symbol test,Theorem yes,Theorem no){
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
}

static Theorem move_set(Symbol x,Theorem in,Theorem same){
  return rewrite(in,fol_object_congruence(same,set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem move_point(Symbol a,Theorem in,Theorem same){
  return rewrite(in,fol_object_congruence(same,set_in(context.Bvar0,ctx_lift(a))));
}

static Theorem reverse_denial(Theorem proof,Symbol a,Symbol b){
  return fol_rewrite(fol_align_conclusion(proof,neg(eq_value(a,b))),
    proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
}

static MapView map_view(DefinitionState *s,Symbol m,Theorem valid){
  MapView v={.s=s,.g=get_thm(valid)->x,.map=m,.darts=unary(require_map_darts(s),m),
    .selector={require_map_edge(s),require_map_node(s),require_map_face(s)},.at=require_graph_apply(s),.valid=valid};
  for(unsigned i=0;i<3;++i)v.graph[i]=unary(v.selector[i],m);
  return v;
}

static Symbol step(const MapView *m,unsigned field,Symbol x){return term(m->at,m->graph[field],x);}
static Symbol field_body(const MapView *m,unsigned field){return term(m->at,ctx_lift(m->graph[field]),context.Bvar0);}
static Symbol orbit_space(const MapView *m,unsigned field){return pair(m->darts,m->graph[field]);}

static Theorem select_field(Theorem triple,unsigned field){
  if(field==EDGE)return logic_and_left(triple);
  Theorem rest=logic_and_right(triple);
  return field==NODE?logic_and_left(rest):logic_and_right(rest);
}

static Theorem rotations(const MapView *m,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(fact(m->s,"map-rotation-products",m->map,x,g),bool_implications_conjoin(logic_weaken(g,m->valid),in));
}

static Theorem closed_carrier(const MapView *m,Symbol g,unsigned field){
  DefinitionState *s=m->s;
  Theorem cl=fact(s,"map-closed-carrier",m->map,Y,g);
  return select_field(open_fact(cl,opened(require_map_closed(s),m->map,m->darts)),field);
}

static Theorem closed_step(const MapView *m,unsigned field,Symbol x,Theorem in){
  DefinitionState *s=m->s;Symbol g=get_thm(in)->x;
  Theorem def=opened(require_closed_under(s),m->darts,m->graph[field]);
  Theorem all=open_fact(closed_carrier(m,g,field),def);
  return fol_align_conclusion(apply(fol_all_eliminate(all,x),in),set_in(step(m,field,x),m->darts));
}

static Theorem normal_identity(const MapView *m,Symbol g){
  Theorem law=four_color_normalization_identity(require_to_finite_map(m->s),m->map);
  return bool_implication_transitive(fol_align_conclusion(logic_weaken(g,m->valid),get_thm(law)->x),law);
}

static Theorem raw_carrier(const MapView *m,Symbol g){
  return four_color_raw_map_field(m->s,require_map_darts(m->s),m->map,p0(m->map),normal_identity(m,g));
}

static Theorem cancel(const MapView *m,unsigned field,Symbol x,Symbol y,
                     Theorem inX,Theorem inY,Theorem equal){
  DefinitionState *s=m->s;Symbol g=get_thm(equal)->x,p=m->graph[field];
  Theorem props=fact(s,"map-permutations",m->map,Y,g);
  Theorem perm=select_field(logic_and_right(props),field);
  Theorem shape=open_fact(perm,opened(require_permutation_on(s),m->darts,p));
  Theorem inj=fol_align_conclusion(logic_and_left(shape),fun_injective(p));
  Theorem dom=fol_align_conclusion(logic_and_left(logic_and_right(shape)),eq_value(fun_domain(p),m->darts));
  Theorem known=logic_eq_symmetry(dom);
  Theorem a=move_set(x,logic_weaken(g,inX),known),b=move_set(y,logic_weaken(g,inY),known);
  FolFold raw;fol_unfold_begin(&raw,m->at);
  Theorem premise=bool_implications_conjoin(inj,bool_implications_conjoin(bool_implications_conjoin(a,b),equal));
  Theorem rule=fun_injective_values(p,x,y);
  Theorem result=bool_implication_transitive(fol_align_conclusion(premise,get_thm(rule)->x),rule);
  fol_fold_end(&raw);
  return result;
}

static Theorem node_nonfixed(DefinitionState *s,Theorem input){
  MapView m=map_view(s,X,logic_and_left(input));
  Symbol x=Y,nx=step(&m,NODE,x),ex=step(&m,EDGE,x),fex=step(&m,FACE,ex);
  Symbol test=eq_value(nx,x),g=both(m.g,test),bridge=require_map_bridgeless(s);
  Theorem rest=logic_and_right(input),in=logic_weaken(g,logic_and_right(rest));
  Theorem exIn=closed_step(&m,EDGE,x,in),fexIn=closed_step(&m,FACE,ex,exIn);
  Theorem move=chain(logic_and_left(rotations(&m,x,in)),
    logic_eq_symmetry(logic_and_right(logic_assume(g))));
  Theorem fexIsX=cancel(&m,NODE,fex,x,fexIn,in,move);
  Symbol space=orbit_space(&m,FACE),fOrbit=term(require_finite_orbit(s),space,ex);
  Theorem self=apply(fact(s,"orbit-self",space,ex,g),exIn);
  Theorem closed=apply(fact(s,"orbit-closed",space,ex,g),closed_carrier(&m,g,FACE));
  closed=open_fact(closed,opened(require_closed_under(s),fOrbit,m.graph[FACE]));
  Theorem next=apply(fol_all_eliminate(closed,ex),self);
  Theorem included=move_point(fOrbit,next,fexIsX);
  Theorem perms=fact(s,"map-permutations",m.map,Y,g);
  Theorem typed=bool_implications_conjoin(logic_and_left(perms),
    bool_implications_conjoin(select_field(logic_and_right(perms),FACE),included));
  Theorem member=apply(fact(s,"orbit-symmetric",space,pair(ex,x),g),typed);
  Theorem bridgeless=open_fact(logic_weaken(g,logic_and_left(rest)),opened(bridge,m.map,m.map));
  Theorem forbidden=apply(fol_all_eliminate(bridgeless,x),in);
  return reject(test,contradict(member,forbidden,boolean.False));
}

static Theorem delete_member(DefinitionState *s,Symbol set,Symbol removed,Symbol x,Symbol g){
  return fact(s,"delete-dart-carrier-member",pair(set,pair(boolean.False,removed)),x,g);
}

static EdgeCut edge_cut(MapView old,Symbol removed,Theorem member){
  DefinitionState *s=old.s;Symbol g=old.g;
  Symbol next=term(require_map_walkup_edge(s),old.map,removed),drop=require_delete_dart_carrier(s);
  Theorem d=raw_carrier(&old,g),raw=move_set(removed,member,d);
  Theorem proof=apply(fact(s,"map-walkup-e-valid",old.map,removed,g),bool_implications_conjoin(old.valid,raw));
  Theorem facts=logic_and_right(proof),same=logic_and_left(facts);
  Theorem move=fol_object_congruence(logic_eq_symmetry(d),term(drop,context.Bvar0,ctx_lift(removed)));
  return (EdgeCut){.before=old,.after=map_view(s,next,logic_and_left(proof)),.cut=removed,
    .survivors=term(drop,old.darts,removed),.oldMember=member,.rawMember=raw,
    .carrier=chain(same,move),.fields=logic_and_right(facts),.shape=d};
}

static Suppression read_suppression(DefinitionState *s,Symbol m,Symbol x,Theorem on){
  Symbol g=get_thm(on)->x,op=require_map_suppress_two(s);
  Theorem definition=opened(require_map_suppress_two_on(s),m,x);
  Theorem law=open_fact(on,definition),rest=logic_and_right(law),typed=logic_and_right(rest);
  Theorem firstMember=logic_and_left(typed),cycle=logic_and_right(typed);
  MapView old=map_view(s,m,logic_and_left(law));
  Symbol z=step(&old,NODE,x);
  Theorem distinct=logic_and_right(cycle);
  EdgeCut first=edge_cut(old,x,firstMember);
  Theorem in=closed_step(&old,NODE,x,firstMember);
  Theorem past=rewrite(bool_implications_conjoin(in,distinct),logic_eq_symmetry(delete_member(s,old.darts,x,z,g)));
  Theorem secondMember=move_set(z,past,logic_eq_symmetry(first.carrier));
  EdgeCut second=edge_cut(first.after,z,secondMember);
  return (Suppression){.s=s,.g=g,.x=x,.z=z,.op=op,.out=term(op,m,x),.drop=require_delete_dart_carrier(s),
    .cut={first,second},.on=on,.plain=logic_and_left(rest),.nz=logic_and_left(cycle),.distinct=distinct};
}

static Theorem suppress_shape(const Suppression *v){
  const MapView *old=&v->cut[0].before;
  Theorem def=opened(v->op,old->map,v->x);
  Symbol expected=v->cut[1].after.map;
  if(get_thm(def)->f==expected)return def;
  Symbol walk=require_map_walkup_edge(v->s);
  ThmBody fields=view(get_thm(def)->f,walk);
  ThmBody value=view(fields.y,old->at);
  Theorem node=proof_equation(theory_node(value.x).definition);
  node=proof_trans(node,fol_equal(get_thm(node)->f,old->graph[NODE]));
  Theorem successor=proof_congruence(old->at,node,proof_refl(v->x));
  Theorem first=fol_equal(fields.x,v->cut[0].after.map);
  return proof_trans(def,proof_congruence(walk,first,successor));
}

static Theorem read_member(const EdgeCut *cut,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem moved=move_set(x,in,logic_weaken(g,cut->carrier));
  return rewrite(moved,delete_member(cut->before.s,cut->before.darts,cut->cut,x,g));
}

static Theorem small_size(const EdgeCut *cut,Symbol g){
  const MapView *m=&cut->before;
  Theorem input=bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,cut->rawMember));
  return apply(fact(m->s,"map-walkup-e-dart-count",m->map,cut->cut,g),input);
}

static Theorem preserves_planarity(const EdgeCut *cut,Theorem planar){
  const MapView *m=&cut->before;
  Symbol g=get_thm(planar)->x;
  Theorem props=bool_implications_conjoin(logic_weaken(g,m->valid),planar);
  Theorem input=bool_implications_conjoin(props,logic_weaken(g,cut->rawMember));
  return apply(fact(m->s,"map-walkup-e-planar",m->map,cut->cut,g),input);
}

static Theorem suppress_valid(const Suppression *v){
  DefinitionState *s=v->s;Symbol g=v->g,m=v->cut[0].before.map;
  Symbol planar=require_map_planar(s),succ=require_successor(s);
  Theorem shape=suppress_shape(v);
  Theorem valid=fol_rewrite_reverse(v->cut[1].after.valid,proof_diagonal_congruence(require_is_finite_map(s),shape));
  Theorem darts=exact(g,proof_diagonal_congruence(require_map_darts(s),shape));
  Theorem reduced=chain(darts,v->cut[1].carrier);
  Symbol body=term(v->drop,context.Bvar0,ctx_lift(v->z));
  reduced=chain(reduced,fol_object_congruence(v->cut[0].carrier,body));
  Theorem size=chain(fol_object_congruence(small_size(&v->cut[1],g),unary(succ,context.Bvar0)),small_size(&v->cut[0],g));
  Symbol count=unary(succ,unary(succ,unary(require_nat_cardinality(s),context.Bvar0)));
  size=chain(fol_object_congruence(darts,count),size);
  Symbol h=both(g,unary(planar,m));
  Theorem plan=logic_and_right(logic_assume(h));
  plan=preserves_planarity(&v->cut[1],preserves_planarity(&v->cut[0],plan));
  plan=fol_rewrite_reverse(plan,proof_diagonal_congruence(planar,shape));
  return bool_implications_conjoin(valid,bool_implications_conjoin(reduced,bool_implications_conjoin(size,logic_curry(plan))));
}

static Theorem cut_values(const EdgeCut *cut,Symbol x,Theorem live){
  const MapView *m=&cut->before;Symbol g=get_thm(live)->x;
  Theorem premises=bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,cut->oldMember));
  Theorem in=move_set(x,live,logic_weaken(g,cut->carrier));
  return apply(fact(m->s,"map-walkup-e-normalized-values",pair(m->map,cut->cut),x,g),bool_implications_conjoin(premises,in));
}

static Theorem choose_value(Theorem equation,bool yes,Theorem condition){
  Symbol rhs=view(get_thm(equation)->y,equality_axioms.Eq).y;
  ThmBody test=view(rhs,conditional.Ite),branches=view(test.y,boolean.Pair);
  Theorem value=four_color_walkup_choose(test.x,branches.x,branches.y,yes,condition);
  return chain(logic_weaken(get_thm(condition)->x,equation),value);
}

static Theorem distinct_from_partner(const Suppression *v,Symbol y,Theorem in,Theorem different,bool first){
  const MapView *m=&v->cut[0].before;
  Symbol target=first?v->x:v->z,other=first?v->z:v->x;
  Symbol g=get_thm(in)->x,test=eq_value(step(m,NODE,y),target),h=both(g,test);
  Theorem base=logic_and_right(logic_assume(h));
  Theorem equality=first?chain(base,logic_eq_symmetry(logic_weaken(h,v->nz))):base;
  Theorem otherIn=first?closed_step(m,NODE,v->x,v->cut[0].oldMember):v->cut[0].oldMember;
  Theorem same=cancel(m,NODE,y,other,in,otherIn,equality);
  return reject(test,contradict(same,logic_weaken(h,different),boolean.False));
}

static Theorem suppress_node(const Suppression *v,Symbol y,Theorem member){
  const EdgeCut *a=&v->cut[0],*b=&v->cut[1];
  Symbol g=get_thm(member)->x;
  Theorem data=read_member(b,y,member),atFirst=logic_and_left(data);
  Theorem old=read_member(a,y,atFirst),in=logic_and_left(old);
  Theorem notX=distinct_from_partner(v,y,in,logic_and_right(data),true);
  Theorem notZ=distinct_from_partner(v,y,in,logic_and_right(old),false);
  Theorem valueA=choose_value(select_field(cut_values(a,y,atFirst),NODE),false,notX);
  Theorem change=fol_object_congruence(valueA,neg(eq_value(context.Bvar0,ctx_lift(v->z))));
  Theorem fresh=rewrite(notZ,logic_eq_symmetry(change));
  Theorem valueB=choose_value(select_field(cut_values(b,y,member),NODE),false,fresh);
  return chain(valueB,valueA);
}

static Theorem raw_survivor(const Suppression *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem carrier=exact(g,proof_diagonal_congruence(require_map_darts(v->s),suppress_shape(v)));
  return move_set(x,member,carrier);
}

static Theorem fold_destination(const Suppression *v,Symbol field,Symbol x,Theorem proof){
  Theorem graph=proof_diagonal_congruence(field,suppress_shape(v));
  Theorem value=proof_congruence(v->cut[1].after.at,graph,proof_refl(x));
  ThmBody eq=view(get_thm(proof)->y,equality_axioms.Eq);
  return chain(exact(get_thm(proof)->x,value),fol_align_conclusion(proof,eq_value(get_thm(value)->f,eq.y)));
}

#include "map-suppress-two-orbits.inc"
#include "map-suppress-two-values.inc"
#include "map-suppress-two-edge.inc"
#include "map-suppress-two-eligible.inc"
#include "map-suppress-two-coloring.inc"
#include "map-minimal-cubic.inc"

Theorem four_color_suppress_two(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool nonfixed=!strcmp(name,"map-bridgeless-node-nonfixed"),valid=!strcmp(name,"map-suppress-two-valid");
  bool orbits=!strcmp(name,"map-suppress-two-orbits");
  bool face=!strcmp(name,"map-suppress-two-face");
  bool edge=!strcmp(name,"map-suppress-two-edge");
  bool eligible=!strcmp(name,"map-suppress-two-eligible");
  bool coloring=!strcmp(name,"map-suppress-two-colorable");
  bool order=!strcmp(name,"map-node-order-two-or-three"),minimal=!strcmp(name,"map-minimal-cubic");
  const char *const base[]={"map-permutations","map-closed-carrier"};
  for(unsigned i=0;i<sizeof(base)/sizeof(*base);++i)(void)four_color_finitary_fact(s,base[i],X,Y);
  if(nonfixed){
    const char *const laws[]={"map-rotation-products","orbit-self","orbit-closed","orbit-symmetric"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(order){
    const char *const laws[]={"orbit-finite","orbit-self","orbit-closed","map-bridgeless-node-nonfixed"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
    (void)cardinal_zero_empty(s,X);(void)cardinal_one_members(s,X,X,Y);
    (void)require_set_theory_theorem(s,set_theory_challenge("successor-membership"));
  }else if(minimal){
    const char *const laws[]={"map-counterexample-valid","map-node-order-two-or-three","map-suppress-two-eligible",
      "map-suppress-two-colorable","permutation-orbit-two","permutation-orbit-three"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else{
    const char *const laws[]={"map-walkup-e-valid","delete-dart-carrier-member"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    if(valid){
      (void)four_color_finitary_fact(s,"map-walkup-e-dart-count",X,Y);
      (void)four_color_finitary_fact(s,"map-walkup-e-planar",X,Y);
    }else if(eligible){
      const char *const rules[]={"map-suppress-two-valid","map-suppress-two-edge","map-suppress-two-orbits","map-node-face-edge","orbit-closed"};
      for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("successor-membership"));
    }else if(coloring){
      const char *const rules[]={"map-suppress-two-valid","map-suppress-two-edge","map-suppress-two-face","map-node-face-edge"};
      for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
      (void)fun_graph_value(s,X,Y,X);(void)four_color_member(s,X);
      for(unsigned i=0;i<2;++i){
        (void)four_color_clamp_digit(s,i);(void)four_color_digit_equal(s,1-i,i);
      }
    }else if(orbits){
      const char *const rules[]={"map-suppress-two-node","permutation-skip-orbit","orbit-least","orbit-self","orbit-subset","orbit-closed"};
      for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
    }else{
      (void)four_color_finitary_fact(s,"map-walkup-e-normalized-values",X,Y);
      if(face)(void)four_color_finitary_fact(s,"map-node-face-edge",X,Y);
      if(edge)(void)four_color_finitary_fact(s,"map-rotation-products",X,Y);
    }
  }
  (void)fun_injective_values(X,X,Y);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_to_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_map_walkup_edge(s),0,2},
    {require_delete_dart_carrier(s),0,2},{require_map_suppress_two(s),0,2},{require_map_suppress_two_on(s),0,2},
    {require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_bridgeless(s),0,1},
    {require_nat_cardinality(s),0,1},{require_successor(s),0,1},{require_finite(s),0,1},
    {require_permutation_skip(s),0,2},{require_map_eligible(s),0,1},{require_map_precubic(s),0,1},
    {require_function_graph(s),2,2},{require_map_coloring(s),0,2},{require_map_colorable(s),0,1},
    {require_to_four_color(s),0,1},{require_cardinality(s),0,1},{require_map_minimal_counterexample(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),result;
  if(nonfixed)result=node_nonfixed(s,input);
  else if(order)result=node_order_two_or_three(s,input);
  else if(minimal)result=minimal_cubic(s,input,law.y);
  else if(valid){
    Suppression v=read_suppression(s,X,Y,input);
    result=suppress_valid(&v);
  }else if(eligible){
    Suppression v=read_suppression(s,X,Y,logic_and_left(input));
    result=suppress_eligible(&v,logic_and_right(input));
  }else if(coloring){
    Suppression v=read_suppression(s,p0(X),p1(X),logic_and_left(input));
    result=suppress_colorable(&v,Y,logic_and_right(input));
  }else if(orbits){
    Suppression v=read_suppression(s,p0(X),p1(X),logic_and_left(input));
    result=suppress_orbits(&v,Y,logic_and_right(input));
  }else{
    Suppression v=read_suppression(s,p0(X),p1(X),logic_and_left(input));
    Theorem member=raw_survivor(&v,Y,logic_and_right(input));
    if(face)result=fold_destination(&v,require_map_face(s),Y,suppress_face(&v,Y,member));
    else if(edge)result=fold_destination(&v,require_map_edge(s),Y,suppress_edge(&v,Y,member));
    else result=fold_destination(&v,require_map_node(s),Y,suppress_node(&v,Y,member));
  }
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
