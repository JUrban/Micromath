#include "walkup-proof.h"
#include "ring-normalization-proof.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

enum { EDGE, NODE };

typedef struct {
  DefinitionState *s;
  Symbol map,darts,graph[2],at;
  Theorem valid,rawCarrier,rawGraph[2];
} ContractMap;

typedef struct {
  ContractMap before,after;
  Symbol cut,live;
  Theorem member,rawMember,carrier,fields;
} FaceCut;

typedef struct {
  DefinitionState *s;
  Symbol guard,x,mate,contract,drop,plain;
  Theorem input,domain,plainRows,shape;
  FaceCut first,second;
} ContractEdge;

static Symbol pair(Symbol a,Symbol b) {return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a) {return unary(boolean.P0,a);}
static Symbol p1(Symbol a) {return unary(boolean.P1,a);}
static Symbol neg(Symbol a) {return unary(boolean.Not,a);}
static Symbol step(const ContractMap *m,unsigned i,Symbol x) {return term(m->at,m->graph[i],x);}

static Theorem truth(Symbol g,Theorem proof) {return logic_from_truth(g,proof_equation(proof));}
static Theorem exact(Symbol g,Theorem proof) {return truth(g,eq_introduce(proof));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g) {
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem apply(Theorem rule,Theorem premise) {
  return logic_apply(rule,fol_align_conclusion(premise,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b) {
  Symbol mid=view(get_thm(a)->y,equality_axioms.Eq).y;
  Symbol end=view(get_thm(b)->y,equality_axioms.Eq).y;
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(mid,end)));
}
static Theorem rewrite(Theorem proof,Theorem equality) {
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}
static Theorem move_set(Symbol x,Theorem proof,Theorem equality) {
  return rewrite(proof,fol_object_congruence(equality,set_in(ctx_lift(x),context.Bvar0)));
}
static Theorem member_rows(Theorem all,Symbol x,Theorem member) {
  return apply(fol_all_eliminate(logic_weaken(get_thm(member)->x,all),x),member);
}

static ContractMap map_view(DefinitionState *s,Symbol m,Theorem valid) {
  Symbol darts=require_map_darts(s),selectors[]={require_map_edge(s),require_map_node(s)};
  Symbol raw[]={p0(p1(m)),p0(p1(p1(m)))};
  Theorem normal=four_color_normalization_identity(require_to_finite_map(s),m);
  normal=bool_implication_transitive(fol_align_conclusion(valid,get_thm(normal)->x),normal);
  ContractMap v={.s=s,.map=m,.darts=unary(darts,m),.at=require_graph_apply(s),.valid=valid,
    .rawCarrier=four_color_raw_map_field(s,darts,m,p0(m),normal)};
  for(unsigned i=0;i<2;++i){
    v.graph[i]=unary(selectors[i],m);
    v.rawGraph[i]=four_color_raw_map_field(s,selectors[i],m,raw[i],normal);
  }
  return v;
}

static Theorem delete_member(DefinitionState *s,Symbol d,Symbol z,Symbol x,Symbol g) {
  return fact(s,"delete-dart-carrier-member",pair(d,pair(boolean.False,z)),x,g);
}

static FaceCut face_cut(ContractMap before,Symbol cut,Theorem member) {
  DefinitionState *s=before.s;
  Symbol g=get_thm(member)->x,drop=require_delete_dart_carrier(s);
  Symbol m=before.map,h=term(require_map_walkup_face(s),m,cut);
  Theorem raw=move_set(cut,member,before.rawCarrier);
  Theorem law=apply(fact(s,"map-walkup-f-valid",m,cut,g),bool_implications_conjoin(before.valid,raw));
  Theorem fields=logic_and_right(law),d=logic_and_left(fields);
  Theorem normalize=fol_object_congruence(logic_eq_symmetry(before.rawCarrier),term(drop,context.Bvar0,ctx_lift(cut)));
  return (FaceCut){.before=before,.after=map_view(s,h,logic_and_left(law)),.cut=cut,
    .live=term(drop,before.darts,cut),.member=member,.rawMember=raw,
    .carrier=chain(d,normalize),.fields=logic_and_right(fields)};
}

static ContractEdge contract_view(DefinitionState *s,Symbol m,Symbol x,Theorem input) {
  Symbol g=get_thm(input)->x,plain=require_map_plain(s),contract=require_map_contract_edge(s);
  Theorem props=logic_and_right(input),plainProof=logic_and_left(props),member=logic_and_right(props);
  ContractMap old=map_view(s,m,logic_and_left(input));
  Symbol z=step(&old,EDGE,x);
  Theorem plainRows=fol_rewrite(plainProof,opened(plain,m,m));
  Theorem closure=fact(s,"map-closed-carrier",m,Y,g);
  closure=logic_and_left(fol_rewrite(closure,opened(require_map_closed(s),m,old.darts)));
  Theorem edgeRows=fol_rewrite(closure,opened(require_closed_under(s),old.darts,old.graph[EDGE]));
  Theorem mateIn=member_rows(edgeRows,x,member);
  Theorem distinct=logic_and_right(member_rows(plainRows,x,member));
  FaceCut first=face_cut(old,x,member);
  Theorem past=rewrite(bool_implications_conjoin(mateIn,distinct),logic_eq_symmetry(delete_member(s,old.darts,x,z,g)));
  FaceCut second=face_cut(first.after,z,move_set(z,past,logic_eq_symmetry(first.carrier)));
  Theorem shape=opened(contract,m,x);
  Symbol walk=require_map_walkup_face(s),edge=require_map_edge(s);
  ThmBody expanded=view(get_thm(shape)->f,walk),mate=view(expanded.y,old.at);
  FolFold rawEdge;
  fol_unfold_begin(&rawEdge,edge);
  Theorem edgeView=fol_equal(mate.x,old.graph[EDGE]);
  fol_fold_end(&rawEdge);
  Theorem newMate=proof_congruence(old.at,edgeView,fol_equal(mate.y,x));
  Theorem firstMap=fol_equal(expanded.x,first.after.map);
  shape=proof_trans(shape,proof_congruence(walk,firstMap,newMate));
  return (ContractEdge){.s=s,.guard=g,.x=x,.mate=z,.contract=contract,.drop=require_delete_dart_carrier(s),
    .plain=plain,.input=input,.domain=member,.plainRows=plainRows,.shape=shape,.first=first,.second=second};
}

static Theorem cut_member(const FaceCut *cut,Symbol x,Theorem live) {
  Symbol g=get_thm(live)->x;
  Theorem on=move_set(x,live,logic_weaken(g,cut->carrier));
  return rewrite(on,delete_member(cut->before.s,cut->before.darts,cut->cut,x,g));
}

static Theorem contract_member(const ContractEdge *v,Symbol x,Theorem live) {
  Theorem carrier=proof_diagonal_congruence(require_map_darts(v->s),v->shape);
  return move_set(x,live,exact(get_thm(live)->x,carrier));
}

static Theorem size_step(const FaceCut *cut) {
  Symbol g=get_thm(cut->member)->x;
  Theorem law=fact(cut->before.s,"map-walkup-f-dart-count",cut->before.map,cut->cut,g);
  return apply(law,bool_implications_conjoin(cut->before.valid,cut->rawMember));
}

static Theorem plan_step(const FaceCut *cut,Theorem plan) {
  Symbol g=get_thm(plan)->x;
  Theorem law=fact(cut->before.s,"map-walkup-f-planar",cut->before.map,cut->cut,g);
  Theorem props=bool_implications_conjoin(logic_weaken(g,cut->before.valid),plan);
  return apply(law,bool_implications_conjoin(props,logic_weaken(g,cut->rawMember)));
}

static Theorem valid_contract(const ContractEdge *v) {
  DefinitionState *s=v->s;
  Symbol g=v->guard,plan=require_map_planar(s),succ=require_successor(s),card=require_nat_cardinality(s);
  Theorem valid=fol_rewrite_reverse(v->second.after.valid,proof_diagonal_congruence(require_is_finite_map(s),v->shape));
  Theorem darts=exact(g,proof_diagonal_congruence(require_map_darts(s),v->shape));
  Theorem carrier=chain(chain(darts,v->second.carrier),
    fol_object_congruence(v->first.carrier,term(v->drop,context.Bvar0,ctx_lift(v->mate))));
  Theorem count=chain(fol_object_congruence(size_step(&v->second),unary(succ,context.Bvar0)),size_step(&v->first));
  count=chain(fol_object_congruence(darts,unary(succ,unary(succ,unary(card,context.Bvar0)))),count);
  Symbol withPlan=both(g,unary(plan,v->first.before.map));
  Theorem planar=plan_step(&v->first,logic_and_right(logic_assume(withPlan)));
  planar=plan_step(&v->second,planar);
  planar=fol_rewrite_reverse(planar,proof_diagonal_congruence(plan,v->shape));
  return bool_implications_conjoin(valid,bool_implications_conjoin(carrier,bool_implications_conjoin(count,logic_curry(planar))));
}

static Theorem edge_misses(const ContractEdge *v,Symbol u,Symbol removed,Theorem on,Theorem differs,Theorem removedEdge) {
  const ContractMap *m=&v->first.before;
  Symbol test=eq_value(step(m,EDGE,u),removed),g=get_thm(on)->x,h=both(g,test);
  Theorem assume=logic_and_right(logic_assume(h));
  Theorem carried=fol_object_congruence(assume,term(m->at,ctx_lift(m->graph[EDGE]),context.Bvar0));
  Theorem twice=logic_and_left(member_rows(v->plainRows,u,logic_weaken(h,on)));
  Theorem impossible=chain(logic_eq_symmetry(twice),chain(carried,logic_weaken(h,removedEdge)));
  Theorem absurd=logic_contradiction(impossible,logic_weaken(h,differs),boolean.False);
  return fol_rewrite(logic_curry(absurd),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem cut_edge(const FaceCut *cut,Symbol u,Theorem on,Theorem different) {
  const ContractMap *m=&cut->before;
  Symbol g=get_thm(on)->x;
  Theorem raw=move_set(u,on,logic_weaken(g,cut->carrier));
  Theorem base=bool_implications_conjoin(logic_weaken(g,m->valid),logic_weaken(g,cut->member));
  Theorem law=fact(m->s,"map-walkup-f-normalized-values",pair(m->map,cut->cut),u,g);
  Theorem value=logic_and_left(apply(law,bool_implications_conjoin(base,raw)));
  ThmBody eq=view(get_thm(value)->y,equality_axioms.Eq),ite=view(eq.y,conditional.Ite);
  ThmBody arms=view(ite.y,boolean.Pair);
  return chain(value,four_color_walkup_choose(ite.x,arms.x,arms.y,false,fol_align_conclusion(different,neg(ite.x))));
}

static Theorem contract_edge_inherited(const ContractEdge *v,Symbol u,Theorem live) {
  const ContractMap *m=&v->first.before;
  Symbol g=get_thm(live)->x;
  Theorem on=contract_member(v,u,live),atSecond=cut_member(&v->second,u,on),atFirst=logic_and_left(atSecond);
  Theorem original=cut_member(&v->first,u,atFirst),old=logic_and_left(original);
  Theorem twice=logic_and_left(member_rows(v->plainRows,v->x,v->domain));
  Theorem once=exact(g,proof_refl(v->mate));
  Theorem missX=edge_misses(v,u,v->x,old,logic_and_right(atSecond),once);
  Theorem missZ=edge_misses(v,u,v->mate,old,logic_and_right(original),twice);
  Theorem first=cut_edge(&v->first,u,atFirst,missX);
  Symbol noMate=neg(eq_value(context.Bvar0,ctx_lift(v->mate)));
  Theorem second=cut_edge(&v->second,u,on,rewrite(missZ,logic_eq_symmetry(fol_object_congruence(first,noMate))));
  Theorem field=proof_diagonal_congruence(require_map_edge(v->s),v->shape);
  Theorem read=proof_congruence(m->at,field,proof_refl(u));
  return chain(exact(g,read),chain(second,first));
}

static Theorem cut_orbit(const FaceCut *cut,unsigned i,Symbol u,Theorem on) {
  const ContractMap *m=&cut->before,*h=&cut->after;
  DefinitionState *s=m->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,op=require_finite_orbit(s),skip=require_permutation_skip(s);
  Theorem props=fact(s,"map-permutations",m->map,Y,g),allPerms=logic_and_right(props);
  Theorem perm=i==EDGE?logic_and_left(allPerms):logic_and_left(logic_and_right(allPerms));
  Theorem source=bool_implications_conjoin(logic_and_left(props),bool_implications_conjoin(perm,logic_weaken(g,cut->member)));
  Theorem member=move_set(u,on,logic_weaken(g,cut->carrier));
  Theorem law=fact(s,"permutation-skip-orbit",pair(m->darts,pair(m->graph[i],cut->cut)),u,g);
  Theorem orbit=apply(law,bool_implications_conjoin(source,member));
  Theorem rawFields=logic_weaken(g,cut->fields);
  Theorem rawGraph=i==EDGE?logic_and_left(rawFields):logic_and_left(logic_and_right(rawFields));
  Theorem rawPair=logic_eq_congruence(boolean.Pair,logic_weaken(g,m->rawCarrier),logic_weaken(g,m->rawGraph[i]));
  Theorem transform=fol_object_congruence(logic_eq_symmetry(rawPair),term(skip,b,ctx_lift(cut->cut)));
  Theorem graph=chain(rawGraph,transform);
  Theorem maps=logic_eq_congruence(boolean.Pair,logic_weaken(g,cut->carrier),graph);
  Theorem conversion=fol_object_congruence(maps,term(op,b,ctx_lift(u)));
  conversion=fol_align_conclusion(conversion,eq_value(term(op,pair(h->darts,h->graph[i]),u),view(get_thm(orbit)->y,equality_axioms.Eq).x));
  return chain(conversion,orbit);
}

static Theorem contract_orbit(const ContractEdge *v,unsigned i,Symbol u,Theorem on,Theorem atFirst) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,op=require_finite_orbit(s),field=i==EDGE?require_map_edge(s):require_map_node(s);
  Theorem first=cut_orbit(&v->first,i,u,atFirst),second=cut_orbit(&v->second,i,u,on);
  Theorem original=fol_object_congruence(first,term(v->drop,context.Bvar0,ctx_lift(v->mate)));
  Theorem ds=proof_diagonal_congruence(require_map_darts(s),v->shape);
  Theorem fs=proof_diagonal_congruence(field,v->shape);
  Theorem maps=proof_congruence(boolean.Pair,ds,fs);
  Theorem from=proof_congruence(op,maps,proof_refl(u));
  return chain(exact(g,from),chain(second,original));
}

#include "contract-edge-geometry.inc"
#include "contract-face-orbits.inc"
#include "contract-edge-eligible.inc"
#include "contract-edge-ring.inc"
#include "contract-residual-ring.inc"

Theorem four_color_contract_edge(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"map-contract-edge-eligible"))return theory_scratch_return(mark,build_contract_edge_eligible(s,target));
  if(!strcmp(name,"map-contract-edge-rlink"))return theory_scratch_return(mark,build_contract_ring_move(s,target,true));
  if(!strcmp(name,"map-contract-edge-ring-labels"))return theory_scratch_return(mark,build_contract_ring_move(s,target,false));
  if(!strcmp(name,"map-contract-residual-no-ring"))return theory_scratch_return(mark,build_residual_ring(s,target));
  bool valid=!strcmp(name,"map-contract-edge-valid"),inherited=!strcmp(name,"map-contract-edge-inherited");
  bool geometry=!strcmp(name,"map-contract-edge-geometry"),atEdge=valid||geometry;
  bool faceRelation=!strcmp(name,"map-contract-edge-face-relation");
  const char *const base[]={"map-closed-carrier","delete-dart-carrier-member","map-walkup-f-valid"};
  for(unsigned i=0;i<sizeof(base)/sizeof(*base);++i)(void)four_color_finitary_fact(s,base[i],X,Y);
  if(valid){
    (void)four_color_finitary_fact(s,"map-walkup-f-dart-count",X,Y);
    (void)four_color_finitary_fact(s,"map-walkup-f-planar",X,Y);
  }else if(inherited)(void)four_color_finitary_fact(s,"map-walkup-f-normalized-values",X,Y);
  else if(geometry){
    const char *const laws[]={"map-contract-edge-inherited","map-contract-edge-orbits","map-permutations","orbit-finite"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const cards[]={"finite-subset","finite-subset-cardinality","finite-cardinality","nat-cardinality-natural"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-subset-order"));
  }
  else if(faceRelation){
    const char *const laws[]={"map-permutations","map-bridgeless-node-nonfixed","map-walkup-f-face-surgery",
      "map-walkup-f-normalized-values","permutation-skip-orbit","permutation-skip-valid","permutation-swap-merge-relation",
      "orbit-fixed-singleton","orbit-equal","orbit-symmetric","orbit-subset","orbit-self","orbit-closed",
      "permutation-closed-inverse","permutation-closed-carrier"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }
  else {
    (void)four_color_finitary_fact(s,"map-permutations",X,Y);
    (void)four_color_finitary_fact(s,"permutation-skip-orbit",X,Y);
  }
  FolOperator ops[]={{require_map_contract_edge(s),0,2},{require_map_walkup_face(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},
    {require_to_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_graph_apply(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
    {require_delete_dart_carrier(s),0,2},{require_permutation_skip(s),0,2},{require_permutation_on(s),0,2},
    {require_finite_orbit(s),0,2},{require_nat_cardinality(s),0,1},{require_successor(s),0,1},
    {require_map_precubic(s),0,1},{require_finite(s),0,1},{require_cardinality(s),0,1},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1},
    {require_map_bridgeless(s),0,1},{require_permutation_successor_swap(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  ContractEdge v=contract_view(s,atEdge?X:p0(X),atEdge?Y:p1(X),atEdge?input:logic_and_left(input));
  Theorem result;
  if(valid)result=valid_contract(&v);
  else if(geometry){
    Theorem plain=contract_edge_plain(&v),precubic=contract_edge_precubic(&v);
    result=bool_implications_conjoin(plain,logic_curry(precubic));
  }
  else if(faceRelation){
    Theorem live=logic_and_right(input),bothLive=logic_and_right(live);
    result=contract_face_relation(&v,p0(Y),p1(Y),logic_and_left(bothLive),logic_and_right(bothLive),logic_and_left(live));
  }
  else {
    Theorem live=logic_and_right(input);
    if(inherited)result=contract_edge_inherited(&v,Y,live);
    else {
      Theorem on=contract_member(&v,Y,live),atFirst=logic_and_left(cut_member(&v.second,Y,on));
      Theorem e=contract_orbit(&v,EDGE,Y,on,atFirst),n=contract_orbit(&v,NODE,Y,on,atFirst);
      result=bool_implications_conjoin(e,n);
    }
  }
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
