#include "internal.h"
#include "presentation-logic.h"
#include "presentation-scope.h"
#include "part-map.h"
#include "structure.h"
#include "contracts.h"

Symbol four_color_presentation_forced_reflexive_body(DefinitionState *s){
  Operations o=operations(s);Symbol f=four_color_presentation_scope_require(s,PS_FORCED);
  return E(A(f,PAIR(R(X),R(X)),R(Y)));
}
/* X=(A,B), Y=(C,hub). */
Symbol four_color_presentation_forced_transitive_body(DefinitionState *s){
  Operations o=operations(s);Symbol f=four_color_presentation_scope_require(s,PS_FORCED);
  return E(IMP(AND(A(f,R(X),P1(R(Y))),A(f,PAIR(P1(R(X)),P0(R(Y))),P1(R(Y)))),
    A(f,PAIR(P0(R(X)),P0(R(Y))),P1(R(Y)))));
}
Symbol four_color_presentation_success_pullback_body(DefinitionState *s){
  Operations o=operations(s);Symbol f=four_color_presentation_scope_require(s,PS_FORCED),
    good=four_color_presentation_scope_require(s,PS_SUCCESS);
  return E(IMP(AND(A(f,R(X),R(Y)),A(good,P1(R(X)),R(Y))),A(good,P0(R(X)),R(Y))));
}
Symbol four_color_presentation_forced_from_success_body(DefinitionState *s){
  Operations o=operations(s);Symbol f=four_color_presentation_scope_require(s,PS_FORCED),
    good=four_color_presentation_scope_require(s,PS_SUCCESS);
  return E(IMP(A(good,P0(R(X)),R(Y)),A(f,R(X),R(Y))));
}
/* X=(hub,(base,(box,oldHypothesis))), Y=newHypothesis. */
Symbol four_color_presentation_obligation_weaken_body(DefinitionState *s){
  Operations o=operations(s);Symbol obligation=four_color_presentation_scope_require(s,PS_OBLIGATION);
  const DefinitionExpr *old=P1(P1(P1(R(X))));
  const DefinitionExpr *next=PAIR(P0(R(X)),PAIR(P0(P1(R(X))),PAIR(P0(P1(P1(R(X)))),R(Y))));
  return E(IMP(AND(IMP(R(Y),old),U(obligation,R(X))),U(obligation,next)));
}
/* X=parent, Y=(left,(right,hub)). Only semantic coverage, not a split program. */
static Symbol cover(DefinitionState *s){
  Operations o=operations(s);Symbol valid=four_color_presentation_scope_require(s,PS_VALID),
    fit=four_color_presentation_scope_require(s,PS_FIT);
  const DefinitionExpr *hub=P1(P1(R(Y))),*point=PAIR(L(hub),B);
  return E(AI(A(valid,L(hub),B),IMP(A(fit,L(R(X)),point),
    OR(A(fit,L(P0(R(Y))),point),A(fit,L(P0(P1(R(Y)))),point)))));
}
GET(require_presentation_cover,"presentationCover",2,cover)
/* data=(parent,(low,(high,(index,cut)))). */
static Symbol plain_split_certificate(DefinitionState *s,Symbol data){
  Operations o=operations(s);
  Symbol next=require_natural_successor(s),three=o.zero;
  for(unsigned i=0;i<3;++i)three=definition_unary(s,next,three);
  const DefinitionExpr *args=P1(R(data)),*lo=P0(args),*hi=P0(P1(args)),*params=P1(P1(args));
  const DefinitionExpr *tail=PAIR(lo,PAIR(hi,PAIR(P0(params),PAIR(P1(params),ZERO))));
  return E(PAIR(R(three),PAIR(P0(R(data)),tail)));
}
Symbol four_color_presentation_plain_split_fit_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),cert=plain_split_certificate(s,X),
    fit=four_color_presentation_scope_require(s,PS_FIT),obs=require_map_degree_observations(s),
    normal=require_to_nat(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
    next=require_natural_successor(s);
  const DefinitionExpr *params=P1(P1(V1)),*point=P1(R(Y)),*hub=U(normal,P0(R(Y))),
    *observations=A(obs,P0(point),PAIR(P1(point),hub)),*index=U(normal,P0(params));
  const DefinitionExpr *low=A(lt,U(normal,A(at,observations,index)),U(next,P1(params))),*parent=A(fit,V0,R(Y));
  return E(IMP(U(check,R(cert)),AND(EQ(A(fit,P0(V1),R(Y)),AND(parent,low)),
    EQ(A(fit,P0(P1(V1)),R(Y)),AND(parent,NOT(low))))));
}
Symbol four_color_presentation_plain_split_cover_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),cert=plain_split_certificate(s,X),covers=require_presentation_cover(s);
  const DefinitionExpr *children=PAIR(P0(V1),PAIR(P0(P1(V1)),R(Y)));
  return E(IMP(U(check,R(cert)),A(covers,V0,children)));
}
/* X=((parent,(low,high)),(base,(lowBase,highBase))), Y=((index,cut),hub). */
Symbol four_color_presentation_plain_split_force_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol check=four_color_parts_require(s,PT_CHECK),forced=four_color_presentation_scope_require(s,PS_FORCED);
  const DefinitionExpr *parent=P0(V0),*base=P0(V1),*children=P1(V0),*bases=P1(V1),*hub=P1(R(Y)),*cut=P0(R(Y));
  Symbol p=E(PAIR(parent,PAIR(P0(children),PAIR(P1(children),cut))));
  Symbol a=E(PAIR(base,PAIR(P0(bases),PAIR(P1(bases),cut))));
  Symbol pc=plain_split_certificate(s,p),bc=plain_split_certificate(s,a);
  const DefinitionExpr *premise=AND(U(check,R(pc)),U(check,R(bc))),*source=A(forced,PAIR(base,parent),hub);
  const DefinitionExpr *low=A(forced,PAIR(P0(bases),P0(children)),hub),*high=A(forced,PAIR(P1(bases),P1(children)),hub);
  return E(IMP(premise,IMP(source,AND(low,high))));
}
/* X=(parent,left), Y=(right,hub). */
Symbol four_color_presentation_cover_success_body(DefinitionState *s){
  Operations o=operations(s);Symbol cover=require_presentation_cover(s),success=four_color_presentation_scope_require(s,PS_SUCCESS);
  return E(IMP(AND(A(cover,V0,PAIR(V1,R(Y))),AND(A(success,V1,P1(R(Y))),A(success,P0(R(Y)),P1(R(Y))))),
    A(success,V0,P1(R(Y)))));
}
/* X=(base,parent), Y=(left,(right,hub)). */
Symbol four_color_presentation_cover_forced_right_body(DefinitionState *s){
  Operations o=operations(s);Symbol cover=require_presentation_cover(s),forced=four_color_presentation_scope_require(s,PS_FORCED),
    success=four_color_presentation_scope_require(s,PS_SUCCESS);
  const DefinitionExpr *hub=P1(P1(R(Y)));
  return E(IMP(AND(A(cover,V1,R(Y)),AND(A(forced,R(X),hub),A(success,P0(R(Y)),hub))),
    A(forced,PAIR(V0,P0(P1(R(Y)))),hub)));
}
/* X=(hub,(base,(parent,(left,(right,leftBase))))), Y=scope hypothesis. */
Symbol four_color_presentation_asymmetric_split_body(DefinitionState *s){
  Operations o=operations(s);Symbol cover=require_presentation_cover(s),forced=four_color_presentation_scope_require(s,PS_FORCED),
    success=four_color_presentation_scope_require(s,PS_SUCCESS),obligation=four_color_presentation_scope_require(s,PS_OBLIGATION);
  const DefinitionExpr *hub=P0(R(X)),*base=P0(P1(R(X))),*parent=P0(P1(P1(R(X))));
  const DefinitionExpr *kids=P1(P1(P1(R(X)))),*left=P0(kids),*right=P0(P1(kids)),*leftBase=P1(P1(kids));
  const DefinitionExpr *leftForced=A(forced,PAIR(leftBase,left),hub),*parentForced=A(forced,PAIR(base,parent),hub);
  const DefinitionExpr *first=U(obligation,PAIR(hub,PAIR(leftBase,PAIR(left,R(Y)))));
  const DefinitionExpr *second=U(obligation,PAIR(hub,PAIR(base,PAIR(right,AND(R(Y),A(success,leftBase,hub))))));
  const DefinitionExpr *result=U(obligation,PAIR(hub,PAIR(base,PAIR(parent,R(Y)))));
  return E(IMP(AND(A(cover,parent,PAIR(left,PAIR(right,hub))),AND(IMP(parentForced,leftForced),AND(first,second))),result));
}
Symbol four_color_presentation_kind_test(DefinitionState *s,Symbol index,Symbol data,unsigned kind){
  Operations o=operations(s);
  Symbol at=four_color_structure_require(s,SC_AT),nat=require_to_nat(s),next=require_natural_successor(s),n=o.zero;
  for(unsigned i=0;i<kind;++i)n=definition_unary(s,next,n);
  const DefinitionExpr *nodes=P0(P1(P1(R(data)))),*node=A(at,nodes,R(index));
  return E(EQ(U(nat,P0(P1(node))),R(n)));
}
static Symbol split_step(DefinitionState *s,unsigned kind,bool equation){
  Operations o=operations(s);
  Symbol test=four_color_presentation_kind_test(s,X,Y,kind),step=four_color_presentation_scope_require(s,PS_STEP),
    claim=four_color_presentation_scope_require(s,PS_PROVED_CLAIM);
  const DefinitionExpr *guard=AND(R(test),A(step,R(X),R(Y))),*result=A(claim,R(X),R(Y));
  return equation?E(EQ(result,ITE(guard,ONE,result))):E(IMP(guard,result));
}
Symbol four_color_presentation_plain_step_body(DefinitionState *s){return split_step(s,1,false);}
Symbol four_color_presentation_typed_step_body(DefinitionState *s){return split_step(s,8,false);}
Symbol four_color_presentation_plain_step_equation_body(DefinitionState *s){return split_step(s,1,true);}
Symbol four_color_presentation_typed_step_equation_body(DefinitionState *s){return split_step(s,8,true);}

Symbol four_color_presentation_label_reuse_body(DefinitionState *s){return split_step(s,3,false);}
Symbol four_color_presentation_local_rotation_body(DefinitionState *s){return split_step(s,4,false);}
Symbol four_color_presentation_local_mirror_body(DefinitionState *s){return split_step(s,5,false);}
Symbol four_color_presentation_closed_rotation_body(DefinitionState *s){return split_step(s,6,false);}
Symbol four_color_presentation_closed_mirror_body(DefinitionState *s){return split_step(s,7,false);}
Symbol four_color_presentation_hubcap_step_body(DefinitionState *s){return split_step(s,0,false);}
Symbol four_color_presentation_match_step_body(DefinitionState *s){return split_step(s,2,false);}

static Symbol presentation_step(DefinitionState *s,bool equation){
 Operations o=operations(s);
 Symbol step=four_color_presentation_scope_require(s,PS_STEP),claim=four_color_presentation_scope_require(s,PS_PROVED_CLAIM);
 const DefinitionExpr *guard=A(step,R(X),R(Y)),*result=A(claim,R(X),R(Y));
 return equation?E(EQ(result,ITE(guard,ONE,result))):E(IMP(guard,result));
}
Symbol four_color_presentation_step_body(DefinitionState *s){return presentation_step(s,false);}
Symbol four_color_presentation_step_equation_body(DefinitionState *s){return presentation_step(s,true);}

/* X=(source box,target box), Y=(hub,point). */
Symbol four_color_presentation_subset_fit_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol fit=four_color_presentation_scope_require(s,PS_FIT),subset=four_color_local_bound_require(s,LB_SUB),
    len=require_list_length(s),nat=require_to_nat(s),add=four_color_structure_require(s,SC_ADD);
  const DefinitionExpr *n=U(nat,P0(R(Y))),*two=A(add,n,n),*width=EQ(U(len,V1),A(add,n,A(add,two,two)));
  return E(IMP(AND(A(subset,V0,V1),AND(width,A(fit,V0,R(Y)))),A(fit,V1,R(Y))));
}

/* X=(hub,typed part), Y=(map,anchor). */
Symbol four_color_presentation_checked_mirror_fit_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
    well=four_color_discharge_require(s,DR_VALID),box=four_color_discharge_require(s,DR_BOX),
    mirror=four_color_discharge_require(s,DR_MIRROR),map_mirror=require_map_mirror(s),face=require_map_face(s),
    at=require_graph_apply(s),len=require_list_length(s),nat=require_to_nat(s);
  const DefinitionExpr *map=U(map_mirror,P0(R(Y))),*point=PAIR(map,A(at,U(face,map),P1(R(Y))));
  const DefinitionExpr *size=EQ(U(len,V1),U(nat,V0));
  const DefinitionExpr *guard=AND(A(valid,V0,R(Y)),AND(U(well,V1),AND(size,A(fit,U(box,V1),PAIR(V0,R(Y))))));
  return E(IMP(guard,AND(A(valid,V0,point),A(fit,U(box,U(mirror,V1)),PAIR(V0,point)))));
}
/* X=(hub,(map,anchor)), Y=another dart of this face. */
Symbol four_color_presentation_valid_same_face_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=four_color_presentation_scope_require(s,PS_VALID),orbit=require_map_face_orbit(s);
  const DefinitionExpr *m=P0(V1),*anchor=P1(V1);
  return E(IMP(AND(A(valid,V0,V1),IN(R(Y),A(orbit,m,anchor))),A(valid,V0,PAIR(m,R(Y)))));
}

Symbol four_color_presentation_valid_mirror_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=four_color_presentation_scope_require(s,PS_VALID),mirror=require_map_mirror(s),
    face=require_map_face(s),at=require_graph_apply(s);
  const DefinitionExpr *reflected=U(mirror,P0(R(Y))),*start=A(at,U(face,reflected),P1(R(Y)));
  return E(IMP(A(valid,R(X),R(Y)),A(valid,R(X),PAIR(reflected,start))));
}
/* X=((original,rotated),(hub,sector offset)), Y=(map,anchor). */
Symbol four_color_presentation_checked_rotation_fit_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
    check=four_color_parts_require(s,PT_CHECK),prefix=require_map_degree_prefix(s),nat=require_to_nat(s),
    add=four_color_structure_require(s,SC_ADD);
  const DefinitionExpr *box=P0(V0),*rotated=P1(V0),*hub=P0(V1),*k=U(nat,P1(V1)),*twice=A(add,k,k);
  const DefinitionExpr *cut=A(add,k,A(add,twice,twice)),*point=PAIR(P0(R(Y)),P1(R(Y)));
  const DefinitionExpr *anchor=P0(A(prefix,k,point)),*next=PAIR(P0(R(Y)),anchor);
  Symbol cert=four_color_part_rotation_certificate(s,E(box),E(rotated),E(cut));
  return E(IMP(AND(U(check,R(cert)),AND(A(valid,hub,R(Y)),A(fit,box,PAIR(hub,R(Y))))),
    AND(A(valid,hub,next),A(fit,rotated,PAIR(hub,next)))));
}
Symbol four_color_presentation_hypotheses_empty_body(DefinitionState *s){
  Operations o=operations(s);Symbol hyps=four_color_presentation_scope_require(s,PS_HYP_ALL);
  return E(EQ(A(hyps,ZERO,R(Y)),ONE));
}
/* X=(old labels,new labels), Y=(nodes,hub). */
Symbol four_color_presentation_hypotheses_same_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol same=four_color_local_bound_require(s,LB_EX_EQ),hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),
    len=require_list_length(s);
  const DefinitionExpr *old=A(hyps,U(len,V0),PAIR(V0,R(Y))),*newer=A(hyps,U(len,V1),PAIR(V1,R(Y)));
  return E(IMP(A(same,V0,V1),EQ(old,newer)));
}
/* X=(new label, labels), Y=(nodes,hub). Labels select successful bases. */
Symbol four_color_presentation_hypotheses_cons_body(DefinitionState *s){
  Operations o=operations(s);Symbol hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),
    good=four_color_presentation_scope_require(s,PS_SUCCESS),at=four_color_structure_require(s,SC_AT),
    nat=require_to_nat(s),len=require_list_length(s),cons=require_list_cons(s);
  const DefinitionExpr *word=A(cons,V0,V1),*node=A(at,P0(R(Y)),U(nat,V0));
  const DefinitionExpr *base=P0(P1(P1(P1(P1(P1(node))))));
  return E(EQ(A(hyps,U(len,word),PAIR(word,R(Y))),
    AND(A(good,base,P1(R(Y))),A(hyps,U(len,V1),PAIR(V1,R(Y))))));
}
Symbol four_color_presentation_fit_same_box_body(DefinitionState *s){
  Operations o=operations(s);Symbol same=four_color_local_bound_require(s,LB_BOX_EQ),
    fit=four_color_presentation_scope_require(s,PS_FIT);
  return E(IMP(A(same,V0,V1),EQ(A(fit,V0,R(Y)),A(fit,V1,R(Y)))));
}
Symbol four_color_presentation_forced_same_box_body(DefinitionState *s){
  Operations o=operations(s);Symbol same=four_color_local_bound_require(s,LB_BOX_EQ),
    forced=four_color_presentation_scope_require(s,PS_FORCED);
  return E(IMP(A(same,V0,V1),AND(A(forced,R(X),R(Y)),A(forced,PAIR(V1,V0),R(Y)))));
}
Symbol four_color_presentation_semantic_root_body(DefinitionState *s){
  Operations o=operations(s);Symbol root=four_color_presentation_scope_require(s,PS_DIRECT_ROOT),
    conclusion=four_color_presentation_scope_require(s,PS_CONCLUSION);
  return E(IMP(U(root,R(X)),U(conclusion,R(X))));
}
