#include "walkup-proof.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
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

static Symbol p0(Symbol a) {return unary(boolean.P0,a);}
static Symbol p1(Symbol a) {return unary(boolean.P1,a);}
static Symbol pair(Symbol a,Symbol b) {return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a) {return unary(boolean.Not,a);}
static Theorem truth(Symbol g,Theorem law) {return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law) {return truth(g,eq_introduce(law));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g) {
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem apply(Theorem rule,Theorem input) {
  return logic_apply(rule,fol_align_conclusion(input,view(get_thm(rule)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b) {
  Symbol middle=view(get_thm(a)->y,equality_axioms.Eq).y,end=view(get_thm(b)->y,equality_axioms.Eq).y;
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(middle,end)));
}
static Theorem rewrite(Theorem proof,Theorem equality) {
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}
static Theorem move_set(Symbol x,Theorem member,Theorem equal) {
  return rewrite(member,logic_eq_argument(sets.In,equal,x,true));
}
static Theorem reject(Theorem conflict,Symbol test) {
  return fol_rewrite(logic_curry(conflict),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}
static Theorem member_rows(Theorem all,Symbol x,Theorem member) {
  return apply(fol_all_eliminate(logic_weaken(get_thm(member)->x,all),x),member);
}

typedef struct {
  DefinitionState *s;
  Symbol m,x,z,at,d,face,space,classes[2],area;
} ContractPart;

static ContractPart contract_part(DefinitionState *s,Symbol m,Symbol x) {
  Symbol at=require_graph_apply(s),d=unary(require_map_darts(s),m),face=require_map_face_orbit(s);
  Symbol z=term(at,unary(require_map_edge(s),m),x),space=pair(d,unary(require_map_face(s),m));
  Symbol a=term(face,m,x),b=term(face,m,z);
  return (ContractPart){.s=s,.m=m,.x=x,.z=z,.at=at,.d=d,.face=face,.space=space,
    .classes={a,b},.area=set_union2(a,b)};
}

static Symbol old_face(const ContractPart *v,Symbol x) {return term(v->face,v->m,x);}

static Theorem old_orbit_equal(const ContractPart *v,Symbol u,Symbol w,Theorem member) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x;
  Theorem type=fact(s,"map-permutations",v->m,Y,g);
  Theorem front=logic_and_left(type),face=logic_and_right(logic_and_right(logic_and_right(type)));
  Theorem uView=opened(v->face,v->m,u),wView=opened(v->face,v->m,w);
  Theorem guard=bool_implications_conjoin(front,bool_implications_conjoin(face,
    fol_rewrite(member,proof_congruence(sets.In,proof_refl(w),uView))));
  Theorem same=apply(fact(s,"orbit-equal",v->space,pair(u,w),g),guard);
  Theorem equation=proof_congruence(equality_axioms.Eq,uView,wView);
  return fol_rewrite_reverse(fol_align_conclusion(same,get_thm(equation)->f),equation);
}

static Theorem old_orbit_self(const ContractPart *v,Symbol u,Theorem live) {
  Symbol g=get_thm(live)->x;
  Theorem raw=apply(fact(v->s,"orbit-self",v->space,u,g),live);
  Theorem equation=proof_congruence(sets.In,proof_refl(u),opened(v->face,v->m,u));
  return fol_rewrite_reverse(fol_align_conclusion(raw,get_thm(equation)->f),equation);
}

static Theorem old_into_joined(const ContractPart *v,Symbol u,Symbol w,Theorem joined,Theorem member) {
  Symbol g=get_thm(member)->x,a=v->classes[0],b=v->classes[1],o=old_face(v,u);
  Theorem outputs[2];
  for(unsigned i=0;i<2;++i) {
    Symbol target=v->classes[i],test=eq_value(o,target),h=both(g,test);
    Theorem same=logic_and_right(logic_assume(h));
    Theorem in=move_set(w,logic_weaken(h,member),same);
    Theorem either=logic_or_intro(in,set_in(w,v->classes[1-i]),i!=0);
    outputs[i]=fol_rewrite_reverse(either,set_union2_membership(w,a,b));
  }
  return logic_or_cases(logic_weaken(g,joined),outputs[0],outputs[1]);
}

static Theorem not_in_joined(const ContractPart *v,Symbol u,Theorem noMatch) {
  Symbol g=get_thm(noMatch)->x,area=v->area,test=set_in(u,area),h=both(g,test);
  Symbol a=v->classes[0],b=v->classes[1],o=old_face(v,u),eqA=eq_value(o,a),eqB=eq_value(o,b);
  Theorem choices=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(u,a,b));
  Symbol roots[]={v->x,v->z};
  Theorem output[2];
  for(unsigned i=0;i<2;++i) {
    Symbol on=both(h,set_in(u,v->classes[i]));
    Theorem same=logic_eq_symmetry(old_orbit_equal(v,roots[i],u,logic_and_right(logic_assume(on))));
    output[i]=logic_or_intro(same,i?eqA:eqB,i!=0);
  }
  Theorem forbidden=logic_or_cases(choices,output[0],output[1]);
  return reject(logic_contradiction(forbidden,logic_weaken(h,noMatch),boolean.False),test);
}

static Theorem joined_region_relation(const ContractPart *v,Symbol u,Symbol w,Theorem live,
                                      Theorem chosen,Theorem inBranch,bool merged) {
  Symbol g=get_thm(live)->x,o=old_face(v,u),previous=set_in(w,o),inArea=set_in(w,v->area);
  Symbol pairIn=both(set_in(u,v->area),inArea),goal=term(boolean.Or,previous,pairIn);
  Symbol hypothesis=both(g,goal),fromOld=both(hypothesis,previous),fromPair=both(hypothesis,pairIn);
  Theorem oldInput=logic_and_right(logic_assume(fromOld));
  Theorem pairInput=logic_and_right(logic_assume(fromPair)),forward,backward;
  if(merged){
    backward=logic_or_cases(logic_and_right(logic_assume(hypothesis)),
      old_into_joined(v,u,w,inBranch,oldInput),logic_and_right(pairInput));
    Symbol h=both(g,inArea);
    Theorem own=old_into_joined(v,u,u,inBranch,old_orbit_self(v,u,live));
    Theorem enters=bool_implications_conjoin(logic_weaken(h,own),logic_and_right(logic_assume(h)));
    forward=logic_or_intro(enters,previous,true);
  }else {
    Theorem outside=not_in_joined(v,u,inBranch);
    Theorem impossible=logic_contradiction(logic_and_left(pairInput),logic_weaken(fromPair,outside),previous);
    backward=logic_or_cases(logic_and_right(logic_assume(hypothesis)),oldInput,impossible);
    forward=logic_or_intro(logic_and_right(logic_assume(both(g,previous))),pairIn,false);
  }
  Theorem equivalence=logic_equivalence(logic_curry(forward),logic_curry(backward));
  return chain(logic_eq_argument(sets.In,chosen,w,true),equivalence);
}

static Theorem joined_face_class(DefinitionState *s,Theorem live) {
  ContractPart v=contract_part(s,p0(X),p1(X));
  Symbol g=get_thm(live)->x,u=p0(Y),w=p1(Y),o=old_face(&v,u);
  Symbol first=eq_value(o,v.classes[0]),second=eq_value(o,v.classes[1]),test=term(boolean.Or,first,second);
  Symbol yes=both(g,test),no=both(g,neg(test)),cls=require_map_contract_face_class(s);
  Theorem definition=opened(cls,X,u);
  Symbol expression=ite(test,v.area,o);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,expression));
  Theorem in=logic_and_right(logic_assume(yes)),out=logic_and_right(logic_assume(no));
  Theorem merged=chain(exact(yes,definition),four_color_walkup_choose(test,v.area,o,true,in));
  Theorem separate=chain(exact(no,definition),four_color_walkup_choose(test,v.area,o,false,out));
  Theorem larger=joined_region_relation(&v,u,w,logic_weaken(yes,live),merged,in,true);
  Theorem unchanged=joined_region_relation(&v,u,w,logic_weaken(no,live),separate,out,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),larger,unchanged);
}

#include "contract-lifting.inc"
#include "contract-coloring-existence.inc"

Theorem four_color_contract_lift(DefinitionState *s,const char *name,Symbol target) {
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"map-contract-coloring-under-bound"))return theory_scratch_return(mark,build_contract_coloring_existence(s,target,true));
  if(!strcmp(name,"map-valid-contract-coloring"))return theory_scratch_return(mark,build_contract_coloring_existence(s,target,false));
  bool lifting=!strcmp(name,"map-contract-lift-coloring");
  const char *const laws[]={"map-permutations","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(lifting) {
    const char *const checks[]={"map-contract-edge-valid","map-contract-edge-inherited","map-contract-edge-face-relation",
      "map-contract-joined-face-class","map-contract-coloring-face-orbit","map-closed-carrier","orbit-closed",
      "delete-dart-carrier-member","to-color-identity","color-member"};
    for(unsigned i=0;i<sizeof(checks)/sizeof(*checks);++i)(void)four_color_finitary_fact(s,checks[i],X,Y);
    (void)fun_graph_value(s,X,Y,X);
  }
  FolOperator ops[]={{require_map_contract_face_class(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_permutation_on(s),0,2},
    {require_map_contract_edge(s),0,2},{require_map_contract_lift(s),0,2},{require_map_contract_class_color(s),0,2},
    {require_map_contract_coloring(s),0,2},{require_map_contract_darts(s),0,2},
    {require_delete_dart_carrier(s),0,2},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_list_cons(s),0,2},{require_function_image(s),0,1},{require_function_graph(s),2,2},
    {require_to_four_color(s),0,1},{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  size_t count=lifting?sizeof(ops)/sizeof(*ops):8;
  fol_operators_begin(folds,count,ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem result=lifting?lift_contract_coloring(s,input):joined_face_class(s,input);
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,count);
  return theory_scratch_return(mark,result);
}
