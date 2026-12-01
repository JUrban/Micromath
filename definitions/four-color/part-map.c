#include "internal.h"
#include "contracts.h"
#include "discharge.h"
#include "structure.h"
#include "parts.h"
#include "quiz-geometry.h"
#include "quiz-match.h"
#include "spoke.h"
#include "part-map.h"
/* Explicitly sequence construction: graph expressions are shared by the
 * definition store, and no C argument-evaluation order chooses symbol IDs. */
static void sector_values(DefinitionState*s,Symbol map,Symbol anchor,Symbol values[5]){
 Symbol edge=require_map_edge(s),face=require_map_face(s),apply=require_graph_apply(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 Symbol e=E(U(edge,R(map))),f=E(U(face,R(map)));
 Symbol x=E(A(apply,R(e),R(anchor))),loc[5];loc[0]=x;
 for(unsigned j=1;j<=5;++j){x=E(A(apply,R(f),R(x)));if(j>=2)loc[j-1]=E(A(apply,R(e),R(x)));}
 for(unsigned j=0;j<5;++j)values[j]=E(U(card,A(orbit,R(map),R(loc[j]))));
}
static Symbol sector(DefinitionState*s){
 Operations o=operations(s);Symbol cons=require_list_cons(s),values[5];
 sector_values(s,X,Y,values);
 Symbol list=o.zero;for(unsigned j=5;j-->0;)list=definition_term(s,cons,values[j],list);
 return list;
}
GET(require_map_degree_sector,"mapDegreeSector",2,sector)
/* Carry (current anchor, observations); append a whole sector per iteration. */
static Symbol observations(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=require_map_degree_sector(s),face=require_map_face(s),apply=require_graph_apply(s),cat=require_list_concat(s);
 const DefinitionExpr *state=P1(B),*x=P0(state),*seen=P1(state),*map=L(R(X));
 const DefinitionExpr *next=PAIR(A(apply,U(face,map),x),A(cat,seen,A(row,map,x)));
 return E(P1(A(rec,PAIR(PAIR(P0(R(Y)),ZERO),P1(R(Y))),next)));
}
GET(require_map_degree_observations,"mapDegreeObservations",2,observations)
/* The same finite construction, with the current dart exposed. X is the
 * number of sectors and Y=(map,anchor). No search/certificate state is added:
 * the second projection is precisely the list used by partMapFit. */
static Symbol prefix(DefinitionState*s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=require_map_degree_sector(s),face=require_map_face(s),apply=require_graph_apply(s),cat=require_list_concat(s);
 const DefinitionExpr *state=P1(B),*x=P0(state),*seen=P1(state),*map=L(P0(R(Y)));
 const DefinitionExpr *next=PAIR(A(apply,U(face,map),x),A(cat,seen,A(row,map,x)));
 return E(A(rec,PAIR(PAIR(P1(R(Y)),ZERO),R(X)),next));
}
GET(require_map_degree_prefix,"mapDegreePrefix",2,prefix)

Symbol four_color_map_degree_prefix_zero_body(DefinitionState*s){
 Operations o=operations(s);Symbol p=require_map_degree_prefix(s);
 return E(EQ(A(p,ZERO,R(Y)),PAIR(P1(R(Y)),ZERO)));
}
Symbol four_color_map_degree_prefix_step_body(DefinitionState*s){
 Operations o=operations(s);Symbol p=require_map_degree_prefix(s),succ=require_natural_successor(s),nat=require_to_nat(s),face=require_map_face(s),at=require_graph_apply(s),cat=require_list_concat(s),sector=require_map_degree_sector(s);
 const DefinitionExpr *old=A(p,U(nat,R(X)),R(Y)),*map=P0(R(Y)),*anchor=P0(old),*word=P1(old);
 return E(EQ(A(p,U(succ,R(X)),R(Y)),PAIR(A(at,U(face,map),anchor),A(cat,word,A(sector,map,anchor)))));
}
Symbol four_color_map_degree_prefix_observations_body(DefinitionState*s){
 Operations o=operations(s);Symbol p=require_map_degree_prefix(s),obs=require_map_degree_observations(s);
 return E(EQ(P1(A(p,R(X),R(Y))),A(obs,P0(R(Y)),PAIR(P1(R(Y)),R(X)))));
}
Symbol four_color_map_degree_sector_shape_body(DefinitionState*s){
 Operations o=operations(s);Symbol sector=require_map_degree_sector(s),list=require_is_list(s),len=require_list_length(s),succ=require_natural_successor(s),five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,succ,five);
 return E(AND(U(list,A(sector,R(X),R(Y))),EQ(U(len,A(sector,R(X),R(Y))),R(five))));
}
Symbol four_color_map_degree_sector_reads_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol sector=require_map_degree_sector(s),at=require_graph_apply(s),list=require_to_list(s),
   next=require_natural_successor(s),word=E(U(list,A(sector,R(X),R(Y)))),values[5],rows[5],index=o.zero;
 sector_values(s,X,Y,values);
 for(unsigned j=0;j<5;++j){
  rows[j]=E(EQ(A(at,R(word),R(index)),R(values[j])));
  if(j<4)index=definition_unary(s,next,index);
 }
 Symbol result=rows[4];
 for(unsigned j=4;j-->0;)result=E(AND(R(rows[j]),R(result)));
 return result;
}
static Symbol prefix_shape_statement(DefinitionState*s,bool decoded){
 Operations o=operations(s);Symbol p=decoded?four_color_discharge_require(s,DR_BOX_ALL):require_map_degree_prefix(s),
  list=require_is_list(s),len=require_list_length(s),nat=require_natural(s),mul=require_integer_nat_mul(s),su=require_natural_successor(s),five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,su,five);
 const DefinitionExpr *prefix=A(p,R(X),R(Y));
 const DefinitionExpr *word=decoded?prefix:P1(prefix);
 return E(IMP(U(nat,R(X)),AND(U(list,word),EQ(U(len,word),A(mul,R(five),R(X))))));
}
Symbol four_color_map_degree_prefix_shape_body(DefinitionState*s){return prefix_shape_statement(s,false);}
Symbol four_color_discharge_box_prefix_shape_body(DefinitionState*s){return prefix_shape_statement(s,true);}
/* X=number of sectors, Y=(part,(map,anchor)). */
Symbol four_color_map_degree_prefix_fit_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol observed=require_map_degree_prefix(s),sector=require_map_degree_sector(s),
  decoded=four_color_discharge_require(s,DR_BOX_ALL),row=four_color_discharge_require(s,DR_BOX_ROW),
  fit=four_color_parts_require(s,PT_FIT),nat=require_natural(s);
 const DefinitionExpr *part=P0(R(Y)),*point=P1(R(Y)),*map=P0(point);
 const DefinitionExpr *box=A(decoded,R(X),part),*degrees=P1(A(observed,R(X),point));
 const DefinitionExpr *here=P0(A(observed,B,L(point)));
 const DefinitionExpr *fitting=A(fit,A(row,B,L(part)),A(sector,L(map),here));
 return E(IMP(U(nat,R(X)),EQ(A(fit,box,degrees),AI(IN(B,L(R(X))),fitting))));
}
static Symbol prefix_indexed_statement(DefinitionState*s,bool decoded){
 Operations o=operations(s);
 Symbol p=decoded?four_color_discharge_require(s,DR_BOX_ALL):require_map_degree_prefix(s),
   len=require_list_length(s),nat=require_natural(s),
   mul=require_integer_nat_mul(s),add=require_integer_add(s),su=require_natural_successor(s),
   at=require_graph_apply(s),list=require_to_list(s),
   sector=decoded?four_color_discharge_require(s,DR_BOX_ROW):require_map_degree_sector(s);
 Symbol five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,su,five);
 const DefinitionExpr *j=P0(B),*k=P1(B),*data=L(R(Y));
 const DefinitionExpr *prefix=A(p,L(R(X)),data);
 const DefinitionExpr *word=decoded?prefix:P1(prefix);
 const DefinitionExpr *row=decoded?A(sector,j,data):A(sector,P0(data),P0(A(p,j,data)));
 const DefinitionExpr *index=A(add,A(mul,L(R(five)),j),k);
 return E(IMP(U(nat,R(X)),AI(AND(IN(j,L(R(X))),IN(k,L(R(five)))),
   AND(IN(index,U(len,word)),EQ(A(at,U(list,word),index),A(at,U(list,row),k))))));
}
Symbol four_color_map_degree_prefix_indexed_value_body(DefinitionState*s){return prefix_indexed_statement(s,false);}
Symbol four_color_discharge_box_prefix_indexed_value_body(DefinitionState*s){return prefix_indexed_statement(s,true);}
Symbol four_color_map_degree_prefix_anchor_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol prefix=require_map_degree_prefix(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),
   card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),at=require_graph_apply(s),list=require_to_list(s);
 const DefinitionExpr *map=P0(R(Y)),*anchor=P1(R(Y)),*face=A(orbit,map,anchor);
 const DefinitionExpr *word=U(list,A(cycle,map,anchor));
 return E(IMP(AND(IN(anchor,U(darts,map)),IN(R(X),U(card,face))),
   EQ(P0(A(prefix,R(X),R(Y))),A(at,word,R(X)))));
}
Symbol four_color_map_degree_native_width_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol native=four_color_structure_require(s,SC_ADD),mul=require_integer_nat_mul(s),
   nat=require_natural(s),next=require_natural_successor(s),five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *twice=A(native,R(X),R(X)),*four=A(native,twice,twice);
 const DefinitionExpr *width=A(native,R(X),four);
 return E(IMP(U(nat,R(X)),AND(U(nat,width),EQ(width,A(mul,R(five),R(X))))));
}
Symbol four_color_map_degree_observations_width_body(DefinitionState *s){
 Operations o=operations(s);Symbol len=require_list_length(s),nat=require_natural(s),add=four_color_structure_require(s,SC_ADD),
  obs=require_map_degree_observations(s);
 const DefinitionExpr *n=P1(R(Y)),*twice=A(add,n,n),*width=A(add,n,A(add,twice,twice));
 return E(IMP(U(nat,n),EQ(U(len,A(obs,R(X),PAIR(P0(R(Y)),n))),width)));
}
Symbol four_color_discharge_box_width_body(DefinitionState *s){
 Operations o=operations(s);Symbol len=require_list_length(s),add=four_color_structure_require(s,SC_ADD),
  decode=four_color_discharge_require(s,DR_BOX);
 const DefinitionExpr *n=U(len,R(X)),*twice=A(add,n,n),*width=A(add,n,A(add,twice,twice));
 return E(EQ(U(len,U(decode,R(X))),width));
}
Symbol four_color_discharge_box_sector_read_body(DefinitionState *s){
 Operations o=operations(s);Symbol len=require_list_length(s),add=four_color_structure_require(s,SC_ADD),
  at=four_color_structure_require(s,SC_AT),decode=four_color_discharge_require(s,DR_BOX),
  row=four_color_discharge_require(s,DR_BOX_ROW),next=require_natural_successor(s),five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *j=P0(R(Y)),*k=P1(R(Y)),*twice=A(add,j,j);
 const DefinitionExpr *offset=A(add,A(add,j,A(add,twice,twice)),k),*box=U(decode,R(X));
 return E(IMP(AND(IN(j,U(len,R(X))),IN(k,R(five))),
  AND(IN(offset,U(len,box)),EQ(A(at,box,offset),A(at,A(row,j,R(X)),k)))));
}
Symbol four_color_discharge_box_prefix_cons_body(DefinitionState *s){
 Operations o=operations(s);Symbol prefix=four_color_discharge_require(s,DR_BOX_ALL),succ=require_successor(s),
  nat=require_natural(s),decode=require_discharge_box_sector(s),cons=require_list_cons(s),cat=require_list_concat(s);
 const DefinitionExpr *h=P0(R(Y)),*t=P1(R(Y)),*word=A(cons,h,t);
 const DefinitionExpr *remaining=A(prefix,R(X),t),*whole=A(prefix,U(succ,R(X)),word);
 return E(IMP(U(nat,R(X)),EQ(whole,A(cat,U(decode,h),remaining))));
}
Symbol four_color_discharge_box_cons_body(DefinitionState *s){
 Operations o=operations(s);Symbol decode=four_color_discharge_require(s,DR_BOX),
  row=require_discharge_box_sector(s),cons=require_list_cons(s),cat=require_list_concat(s);
 return E(EQ(U(decode,A(cons,R(X),R(Y))),A(cat,U(row,R(X)),U(decode,R(Y)))));
}
Symbol four_color_map_degree_prefix_head_body(DefinitionState *s){
 Operations o=operations(s);Symbol prefix=require_map_degree_prefix(s),succ=require_successor(s),nat=require_natural(s),
  face=require_map_face(s),at=require_graph_apply(s),sector=require_map_degree_sector(s),cat=require_list_concat(s);
 const DefinitionExpr *m=P0(R(Y)),*x=P1(R(Y)),*next=A(at,U(face,m),x),*head=A(sector,m,x);
 const DefinitionExpr *from=A(prefix,U(succ,R(X)),R(Y)),*tail=A(prefix,R(X),PAIR(m,next));
 return E(IMP(U(nat,R(X)),AND(EQ(P0(from),P0(tail)),EQ(P1(from),A(cat,head,P1(tail))))));
}
Symbol four_color_map_degree_observations_head_body(DefinitionState *s){
 Operations o=operations(s);Symbol obs=require_map_degree_observations(s),succ=require_successor(s),nat=require_natural(s),
  face=require_map_face(s),at=require_graph_apply(s),sector=require_map_degree_sector(s),cat=require_list_concat(s);
 const DefinitionExpr *m=P0(R(X)),*x=P1(R(X)),*next=A(at,U(face,m),x),*head=A(sector,m,x);
 return E(IMP(U(nat,R(Y)),EQ(A(obs,m,PAIR(x,U(succ,R(Y)))),A(cat,head,A(obs,m,PAIR(next,R(Y)))))));
}
/* The target table decodes a converse part directly. This fit has the
 * corresponding raw decode and its own number of observation sectors. */
static Symbol raw_discharge_fit(DefinitionState *s){
 Operations o=operations(s);Symbol box=four_color_discharge_require(s,DR_BOX),fit=four_color_parts_require(s,PT_FIT),
  len=require_list_length(s),obs=require_map_degree_observations(s);
 const DefinitionExpr *degrees=A(obs,P0(R(Y)),PAIR(P1(R(Y)),U(len,R(X))));
 return E(A(fit,U(box,R(X)),degrees));
}
GET(require_map_discharge_raw_fit,"mapDischargeRawFit",2,raw_discharge_fit)
Symbol four_color_discharge_box_fit_empty_body(DefinitionState *s){
 Operations o=operations(s);Symbol fit=require_map_discharge_raw_fit(s);
 return E(A(fit,ZERO,R(X)));
}
Symbol four_color_discharge_box_fit_cons_body(DefinitionState *s){
 Operations o=operations(s);Symbol raw=require_map_discharge_raw_fit(s),fit=four_color_parts_require(s,PT_FIT),
  box=require_discharge_box_sector(s),obs=require_map_degree_sector(s),at=require_graph_apply(s),
  face=require_map_face(s),cons=require_list_cons(s);
 const DefinitionExpr *head=V0,*tail=V1,*m=P0(R(Y)),*x=P1(R(Y));
 const DefinitionExpr *here=A(fit,U(box,head),A(obs,m,x)),*next=A(at,U(face,m),x);
 const DefinitionExpr *rest=A(raw,tail,PAIR(m,next));
 return E(IMP(AND(here,rest),A(raw,A(cons,head,tail),R(Y))));
}
static Symbol discharge_sector_constraints(DefinitionState *s){
 Operations o=operations(s);Symbol has=four_color_parts_require(s,PT_CONTAINS),
  read=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  norm=require_to_nat(s),next=require_natural_successor(s);
 Symbol map=E(P0(R(X))),point=E(P1(R(X))),degrees[5],fits[5],index=o.zero,prev=o.zero;
 sector_values(s,map,point,degrees);
 for(unsigned i=0;i<5;++i){
  Symbol contains=E(A(has,A(read,P1(R(Y)),R(index)),R(degrees[i])));
  fits[i]=i<2?contains:E(IMP(NOT(A(lt,U(norm,P0(R(Y))),R(prev))),R(contains)));
  if(i<4){prev=index;index=definition_unary(s,next,index);}
 }
 Symbol premise=fits[4];
 for(unsigned i=4;i-->0;)premise=E(AND(R(fits[i]),R(premise)));
 return premise;
}
GET(require_discharge_sector_constraints,"dischargeSectorConstraints",2,discharge_sector_constraints)
Symbol four_color_discharge_sector_fit_active_body(DefinitionState *s){
 Operations o=operations(s);Symbol sector=require_map_degree_sector(s),decode=require_discharge_box_sector(s),
  fit=four_color_parts_require(s,PT_FIT),constraints=require_discharge_sector_constraints(s);
 return E(IMP(A(constraints,R(X),R(Y)),A(fit,U(decode,R(Y)),A(sector,V0,V1))));
}
Symbol four_color_discharge_map_sector_constraints_body(DefinitionState *s){
 Operations o=operations(s);Symbol exact=require_discharge_map_exact_fit(s),darts=require_map_darts(s),
  norm=require_to_discharge_part(s),len=require_list_length(s),row=four_color_discharge_require(s,DR_SECTOR_AT),
  at=require_graph_apply(s),cycle=require_map_face_cycle(s),list=require_to_list(s),
  constraints=require_discharge_sector_constraints(s);
 const DefinitionExpr *rule=V0,*m=P0(V1),*a=P1(V1),*i=R(Y);
 const DefinitionExpr *origin=A(at,U(list,A(cycle,m,a)),i);
 const DefinitionExpr *guard=AND(IN(a,U(darts,m)),AND(A(exact,rule,V1),AND(EQ(U(norm,rule),rule),IN(i,U(len,rule)))));
 return E(IMP(guard,A(constraints,PAIR(m,origin),A(row,rule,i))));
}
/* X=((map,anchor),(sector,cell)), Y is the existing quiz match data tuple. */
static Symbol map_degree_cell(DefinitionState*s,bool exact_degree){
 Operations o=operations(s);
 Symbol darts=require_map_darts(s),exact=require_part_map_exact_fit(s),nat=require_natural(s),
   next=require_natural_successor(s),cell=four_color_quiz_match_require(s,QM_CELL),
   has=four_color_parts_require(s,PT_CONTAINS),cycle=require_map_face_cycle(s),
   list=require_to_list(s),at=require_graph_apply(s),sector=require_map_degree_sector(s);
 Symbol five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *map=P0(V0),*anchor=P1(V0),*j=P0(V1),*k=P1(V1),
   *hub=P0(P1(R(Y))),*box=P0(P1(P1(R(Y))));
 const DefinitionExpr *live=IN(anchor,U(darts,map)),*inside=AND(IN(j,hub),IN(k,R(five)));
 const DefinitionExpr *observed=A(exact,box,PAIR(map,PAIR(anchor,hub)));
 const DefinitionExpr *here=A(at,U(list,A(cycle,map,anchor)),j);
 const DefinitionExpr *value=A(at,U(list,A(sector,map,here)),k);
 const DefinitionExpr *range=A(cell,V1,R(Y)),*guard=AND(live,AND(observed,AND(U(nat,hub),inside)));
 if(!exact_degree)return E(IMP(guard,A(has,range,value)));
 Symbol arity=four_color_quiz_match_require(s,QM_ARITY),lt=four_color_structure_require(s,SC_LT);
 const DefinitionExpr *degree=U(arity,range);
 return E(IMP(AND(guard,A(lt,ZERO,degree)),EQ(value,degree)));
}
Symbol four_color_map_degree_cell_fits_body(DefinitionState*s){return map_degree_cell(s,false);}
Symbol four_color_map_degree_cell_arity_body(DefinitionState*s){return map_degree_cell(s,true);}
Symbol four_color_map_degree_match_hub_natural_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol check=four_color_quiz_match_require(s,QM_CHECK),nat=require_natural(s);
 return E(IMP(U(check,R(X)),U(nat,P0(P1(R(X))))));
}
/* A positive quiz reading comes from a genuine singleton interval. */
Symbol four_color_map_degree_quiz_exact_arity_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol arity=four_color_quiz_match_require(s,QM_ARITY),has=four_color_parts_require(s,PT_CONTAINS),
   lt=four_color_structure_require(s,SC_LT),nat=require_natural(s);
 const DefinitionExpr *a=U(arity,R(X));
 return E(IMP(AND(U(nat,R(Y)),AND(A(lt,ZERO,a),A(has,R(X),R(Y)))),EQ(R(Y),a)));
}
static Symbol map_degree_sector_index(DefinitionState*s,bool previous){
 Operations o=operations(s);
 Symbol go=four_color_quiz_match_require(s,QM_NEXT),back=four_color_quiz_match_require(s,QM_PREV),
   nat=require_natural(s),succ=require_natural_successor(s);
 const DefinitionExpr *hub=P0(P1(R(Y))),*i=R(X),*next=U(succ,i),*j=A(go,i,R(Y)),*k=A(back,i,R(Y));
 const DefinitionExpr *guard=AND(U(nat,hub),IN(i,hub));
 if(previous)return E(IMP(guard,AND(IN(k,hub),EQ(A(go,k,R(Y)),i))));
 return E(IMP(guard,AND(IN(j,hub),EQ(j,ITE(EQ(next,hub),ZERO,next)))));
}
Symbol four_color_map_degree_sector_next_body(DefinitionState*s){return map_degree_sector_index(s,false);}
Symbol four_color_map_degree_sector_prev_body(DefinitionState*s){return map_degree_sector_index(s,true);}
Symbol four_color_map_degree_sector_locations_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol go=four_color_quiz_match_require(s,QM_NEXT),back=four_color_quiz_match_require(s,QM_PREV),
   darts=require_map_darts(s),f=require_map_face(s),card=require_nat_cardinality(s),orbit=require_map_face_orbit(s),
   cycle=require_map_face_cycle(s),list=require_to_list(s),at=require_graph_apply(s);
 const DefinitionExpr *map=V0,*anchor=V1,*i=P0(R(Y)),*data=P1(R(Y)),*hub=P0(P1(data));
 const DefinitionExpr *j=A(go,i,data),*k=A(back,i,data),*word=U(list,A(cycle,map,anchor));
 const DefinitionExpr *live=IN(anchor,U(darts,map)),*size=EQ(U(card,A(orbit,map,anchor)),hub);
 const DefinitionExpr *one=A(at,word,i),*two=A(at,word,j),*before=A(at,word,k),*face=U(f,map);
 const DefinitionExpr *positions=AND(IN(j,hub),IN(k,hub));
 return E(IMP(AND(live,AND(size,IN(i,hub))),AND(positions,
   AND(EQ(A(at,face,one),two),EQ(A(at,face,before),one)))));
}
Symbol four_color_map_degree_quiz_fan_values_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol fan=four_color_quiz_match_require(s,QM_FAN),cell=four_color_quiz_match_require(s,QM_CELL),
   arity=four_color_quiz_match_require(s,QM_ARITY),lt=four_color_structure_require(s,SC_LT),
   next=require_natural_successor(s),num[9];
 num[0]=o.zero;for(unsigned j=1;j<9;++j)num[j]=definition_unary(s,next,num[j-1]);
 const DefinitionExpr *offset=A(fan,R(X),R(Y)),*degree=U(arity,A(cell,PAIR(R(X),ZERO),R(Y)));
 Symbol cases=o.zero;
 for(unsigned j=4;j-->0;){
  Symbol choice=E(AND(EQ(degree,R(num[j+5])),EQ(offset,R(num[j]))));
  cases=j==3?choice:E(OR(R(choice),R(cases)));
 }
 return E(IMP(A(lt,offset,R(num[4])),R(cases)));
}
/* X=(map,anchor), Y=(match data,location). Only a positive range records
 * the degree of an active location. */
static Symbol map_degree_location(DefinitionState*s,unsigned direction){
 Operations o=operations(s);
 Symbol exact=require_part_map_exact_fit(s),nat=require_natural(s),darts=require_map_darts(s),
   valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
   range=four_color_quiz_match_require(s,QM_RANGE),lt=four_color_structure_require(s,SC_LT),
   loc=require_map_quiz_location(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *map=V0,*anchor=V1,*data=P0(R(Y)),*where=P1(R(Y)),
   *hub=P0(P1(data)),*box=P0(P1(P1(data)));
 const DefinitionExpr *size=U(nat,hub),*fit=A(exact,box,PAIR(map,PAIR(anchor,hub)));
 const DefinitionExpr *eligible=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *exposed=A(range,where,data),*d=A(loc,map,PAIR(anchor,where));
 const DefinitionExpr *indices=AND(IN(P1(where),hub),IN(P0(where),R(four_color_map_quiz_kind(s,20))));
 const DefinitionExpr *guard=AND(eligible,AND(fit,AND(size,AND(indices,A(lt,ZERO,exposed)))));
 if(!direction)return E(IMP(guard,EQ(U(card,A(orbit,map,d)),exposed)));
 Symbol step=four_color_quiz_match_require(s,direction==1?QM_STEP_L:QM_STEP_R),
   n=require_map_node(s),e=require_map_edge(s),at=require_graph_apply(s);
 const DefinitionExpr *destination=A(step,where,data),*node=U(n,map),*edge=U(e,map);
 const DefinitionExpr *active=NOT(EQ(P0(destination),ZERO));
 const DefinitionExpr *start=direction==1?A(at,node,d):d;
 const DefinitionExpr *end=A(at,node,A(at,edge,start));
 const DefinitionExpr *typed=AND(IN(P0(destination),R(four_color_map_quiz_kind(s,20))),IN(P1(destination),hub));
 return E(IMP(AND(eligible,AND(fit,AND(size,AND(indices,active)))),
   AND(typed,EQ(end,A(loc,map,PAIR(anchor,destination))))));
}
Symbol four_color_map_degree_location_range_body(DefinitionState*s){return map_degree_location(s,0);}
Symbol four_color_map_degree_location_left_body(DefinitionState*s){return map_degree_location(s,1);}
Symbol four_color_map_degree_location_right_body(DefinitionState*s){return map_degree_location(s,2);}
Symbol four_color_map_degree_range_nonnil_body(DefinitionState*s){
 Operations o=operations(s);Symbol range=four_color_quiz_match_require(s,QM_RANGE),lt=four_color_structure_require(s,SC_LT);
 return E(IMP(A(lt,ZERO,A(range,R(X),R(Y))),NOT(EQ(P0(R(X)),ZERO))));
}
/* A checked root pair crosses an actual ambient edge. */
Symbol four_color_map_degree_match_root_edge_body(DefinitionState*s){
 Operations o=operations(s);
 Symbol exact=require_part_map_exact_fit(s),darts=require_map_darts(s),valid=require_is_finite_map(s),
   minimal=require_map_minimal_counterexample(s),check=four_color_quiz_match_require(s,QM_CHECK),
   at=four_color_structure_require(s,SC_AT),location=require_map_quiz_location(s),
   apply=require_graph_apply(s),edge=require_map_edge(s);
 const DefinitionExpr *map=V0,*anchor=V1,*quiz=P0(R(Y)),*hub=P0(P1(R(Y))),*box=P0(P1(P1(R(Y))));
 const DefinitionExpr *locs=P0(P1(P1(P1(R(Y))))),*left=P0(P1(P1(quiz))),*right=P0(P1(P1(P1(quiz))));
 const DefinitionExpr *x=A(location,map,PAIR(anchor,A(at,locs,left))),*y=A(location,map,PAIR(anchor,A(at,locs,right)));
 const DefinitionExpr *eligible=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *fit=A(exact,box,PAIR(map,PAIR(anchor,hub)));
 return E(IMP(AND(eligible,AND(fit,U(check,R(Y)))),EQ(A(apply,U(edge,map),x),y)));
}
static Symbol fit(DefinitionState*s){
 Operations o=operations(s);Symbol observations=require_map_degree_observations(s),fit=four_color_parts_require(s,PT_FIT),len=require_list_length(s),nat=require_to_nat(s),add=four_color_structure_require(s,SC_ADD);
 const DefinitionExpr *n=U(nat,P1(P1(R(Y)))),*two=A(add,n,n),*four=A(add,two,two),*five=A(add,n,four);
 return E(AND(EQ(U(len,R(X)),five),A(fit,R(X),A(observations,P0(R(Y)),P1(R(Y))))));
}
GET(require_part_map_fit,"partMapFit",2,fit)
static Symbol exact_fit(DefinitionState*s){
 Operations o=operations(s);Symbol fit=require_part_map_fit(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),nat=require_to_nat(s);
 const DefinitionExpr *hub=U(card,A(orbit,P0(R(Y)),P0(P1(R(Y)))));
 return E(AND(EQ(hub,U(nat,P1(P1(R(Y))))),A(fit,R(X),R(Y))));
}
GET(require_part_map_exact_fit,"partMapExactFit",2,exact_fit)

/* X is the suffix count, Y=(prefix count,(map,anchor)). The two projections
 * compose without assuming an eta law for an arbitrary state object. */
Symbol four_color_map_degree_prefix_compose_body(DefinitionState *s){
 Operations o=operations(s);Symbol prefix=require_map_degree_prefix(s),add=require_integer_add(s),
  nat=require_natural(s),cat=require_list_concat(s);
 const DefinitionExpr *a=P0(R(Y)),*data=P1(R(Y)),*first=A(prefix,a,data),*suffix=PAIR(P0(data),P0(first));
 const DefinitionExpr *left=A(prefix,A(add,a,R(X)),data),*right=A(prefix,R(X),suffix);
 return E(IMP(AND(U(nat,R(X)),U(nat,a)),AND(EQ(P0(left),P0(right)),EQ(P1(left),A(cat,P1(first),P1(right))))));
}
Symbol four_color_map_degree_prefix_period_body(DefinitionState *s){
 Operations o=operations(s);Symbol prefix=require_map_degree_prefix(s),darts=require_map_darts(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *n=U(card,A(orbit,R(X),R(Y)));
 return E(IMP(AND(IN(R(Y),U(darts,R(X))),IN(ZERO,n)),EQ(P0(A(prefix,n,PAIR(R(X),R(Y)))),R(Y))));
}

/* X=(front sectors,back sectors), Y=(map,anchor). The same two observation
 * blocks occur in opposite order after moving the anchor through the front. */
Symbol four_color_map_degree_observations_split_body(DefinitionState *s){
 Operations o=operations(s);Symbol prefix=require_map_degree_prefix(s),obs=require_map_degree_observations(s),
  darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  nat=require_natural(s),add=require_integer_add(s),cat=require_list_concat(s);
 const DefinitionExpr *M=P0(R(Y)),*z=P1(R(Y)),*a=V0,*b=V1,*n=U(card,A(orbit,M,z)),*pivot=P0(A(prefix,a,PAIR(M,z)));
 const DefinitionExpr *front=A(obs,M,PAIR(z,a)),*back=A(obs,M,PAIR(pivot,b));
 const DefinitionExpr *base=A(obs,M,PAIR(z,n)),*shifted=A(obs,M,PAIR(pivot,n));
 const DefinitionExpr *shape=AND(U(nat,a),U(nat,b)),*cycle=AND(IN(z,U(darts,M)),IN(ZERO,n));
 return E(IMP(AND(shape,AND(cycle,EQ(n,A(add,a,b)))),AND(EQ(base,A(cat,front,back)),EQ(shifted,A(cat,back,front)))));
}
