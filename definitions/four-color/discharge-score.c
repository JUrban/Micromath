#include "internal.h"
#include "hubcap-assembly.h"
#include "contracts.h"
#include "discharge-score.h"
#include "definitions/cardinals.h"
#include "part-map.h"
#include "replacements.h"
#include "spoke.h"
#include "scalar-count.h"
#include "masks.h"
/* Count exact fits of the full symmetrized multiset. In particular, do not
 * replace incoming transfers by the converse-rule over-approximation. */
static Symbol outgoing(DefinitionState*s){
 Operations o=operations(s);Symbol base=require_discharge_base_rules(s),sym=four_color_discharge_require(s,DR_SYM),fit=require_discharge_map_exact_fit(s),face=require_map_face(s),inv=require_inverse(s),app=require_graph_apply(s),rec=require_natural_recursion(s),len=require_list_length(s),at=four_color_structure_require(s,SC_AT),su=require_natural_successor(s);
 Symbol rules=definition_unary(s,sym,base);
 const DefinitionExpr *back=U(inv,U(face,R(X))),*anchor=A(app,back,A(app,back,R(Y)));
 return E(A(rec,PAIR(ZERO,U(len,R(rules))),ITE(A(fit,A(at,L(R(rules)),P0(B)),PAIR(L(R(X)),L(anchor))),U(su,P1(B)),P1(B))));
}
GET(require_map_discharge_outgoing,"mapDischargeOutgoing",2,outgoing)
static Symbol score(DefinitionState*s){
 Symbol out=require_map_discharge_outgoing(s),edge=require_map_edge(s),app=require_graph_apply(s),sub=require_integer_sub(s);
 return E(A(sub,A(out,R(X),A(app,U(edge,R(X)),R(Y))),A(out,R(X),R(Y))));
}
GET(require_map_discharge_score,"mapDischargeScore",2,score)
static Symbol score_prefix(DefinitionState *s){
 Operations o=operations(s);Symbol score=require_map_discharge_score(s),face=require_map_face(s),at=require_graph_apply(s),
  rec=require_natural_recursion(s),snoc=require_list_snoc(s);
 const DefinitionExpr *state=P1(B),*dart=P0(state),*seen=P1(state),*map=L(P0(R(Y)));
 const DefinitionExpr *step=PAIR(A(at,U(face,map),dart),A(snoc,seen,A(score,map,dart)));
 return E(A(rec,PAIR(PAIR(P1(R(Y)),ZERO),R(X)),step));
}
GET(require_map_discharge_score_prefix,"mapDischargeScorePrefix",2,score_prefix)
static Symbol scores(DefinitionState*s){
 Operations o=operations(s);Symbol score=require_map_discharge_score(s),face=require_map_face(s),app=require_graph_apply(s),rec=require_natural_recursion(s),cat=require_list_concat(s),single=require_list_singleton(s);
 const DefinitionExpr *state=P1(B),*x=P0(state),*seen=P1(state),*map=L(R(X));
 return E(P1(A(rec,PAIR(PAIR(P0(R(Y)),ZERO),P1(R(Y))),PAIR(A(app,U(face,map),x),A(cat,seen,U(single,A(score,map,x)))))));
}
GET(require_map_discharge_scores,"mapDischargeScores",2,scores)
static Symbol charge(DefinitionState*s){
 Operations o=operations(s);Symbol scores=require_map_discharge_scores(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),charge=four_color_hubcap_require(s,HC_CHARGE);
 const DefinitionExpr *n=U(card,A(orbit,R(X),R(Y)));
 return E(A(charge,PAIR(n,ZERO),A(scores,R(X),PAIR(R(Y),n))));
}
GET(require_map_discharge_charge,"mapDischargeCharge",2,charge)

/* X=(map,first anchor), Y=second anchor. */
Symbol four_color_map_discharge_charge_same_face_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol op=require_map_discharge_charge(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *map=V0,*first=V1,*second=R(Y),*carrier=U(darts,map);
 const DefinitionExpr *guard=AND(IN(first,carrier),AND(IN(second,carrier),EQ(A(orbit,map,first),A(orbit,map,second))));
 return E(IMP(guard,EQ(A(op,map,first),A(op,map,second))));
}

/* X=(first map,anchor), Y=(second map,anchor). */
Symbol four_color_discharge_charge_congruent_faces_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol charge=require_map_discharge_charge(s),score=require_map_discharge_score(s),
  darts=require_map_darts(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *m=V0,*a=V1,*r=P0(R(Y)),*x=P1(R(Y));
 const DefinitionExpr *first=A(orbit,m,a),*second=A(orbit,r,x);
 const DefinitionExpr *weights=AI(IN(B,L(first)),EQ(A(score,L(m),B),A(score,L(r),B)));
 const DefinitionExpr *guard=AND(IN(a,U(darts,m)),AND(IN(x,U(darts,r)),AND(EQ(first,second),weights)));
 return E(IMP(guard,EQ(A(charge,m,a),A(charge,r,x))));
}

static Symbol discharge_mirror_value_body(DefinitionState *s,Symbol value){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*r=U(mirror,m);
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
 return E(IMP(guard,EQ(A(value,r,x),A(value,m,x))));
}
Symbol four_color_discharge_score_mirror_body(DefinitionState *s){return discharge_mirror_value_body(s,require_map_discharge_score(s));}
Symbol four_color_discharge_charge_mirror_body(DefinitionState *s){return discharge_mirror_value_body(s,require_map_discharge_charge(s));}

/* For a prefix use X=count,Y=part. For the completed mirror use X=part. */
static Symbol discharge_reoriented_rows_body(DefinitionState *s,bool prefix,bool reflect){
 Operations o=operations(s);
 Symbol mirror=four_color_discharge_require(s,reflect?DR_REFLECT:DR_MIRROR),
  fold=four_color_discharge_require(s,reflect?DR_REFLECT_ALL:DR_MIRROR_ALL),
  row=four_color_discharge_require(s,reflect?DR_REFLECT_ROW:DR_MIRROR_ROW),len=require_list_length(s),valid=require_is_list(s),
  read=four_color_structure_require(s,SC_AT),at=prefix?require_graph_apply(s):read,nat=require_natural(s);
 const DefinitionExpr *part=prefix?R(Y):R(X),*n=prefix?R(X):U(len,part),*word=prefix?A(fold,n,part):U(mirror,part);
 const DefinitionExpr *item=A(read,A(row,B,L(part)),ZERO);
 const DefinitionExpr *rows=AI(IN(B,L(n)),EQ(A(at,L(word),B),item));
 const DefinitionExpr *shape=AND(U(valid,word),AND(EQ(U(len,word),n),rows));
 return prefix?E(IMP(U(nat,n),shape)):E(shape);
}
Symbol four_color_discharge_mirror_prefix_body(DefinitionState *s){return discharge_reoriented_rows_body(s,true,false);}
Symbol four_color_discharge_mirror_rows_body(DefinitionState *s){return discharge_reoriented_rows_body(s,false,false);}
Symbol four_color_discharge_reflect_prefix_body(DefinitionState *s){return discharge_reoriented_rows_body(s,true,true);}
Symbol four_color_discharge_reflect_rows_body(DefinitionState *s){return discharge_reoriented_rows_body(s,false,true);}

/* X=width, Y=bounded sector. A left cut of width-1 is one right step. */
Symbol four_color_discharge_rotation_predecessor_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol rotate=four_color_parts_require(s,PT_ROT_INDEX),prev=four_color_quiz_match_require(s,QM_PREV),
  sub=four_color_structure_require(s,SC_SUB),su=require_natural_successor(s),nat=require_natural(s);
 const DefinitionExpr *n=R(X),*i=R(Y),*k=A(sub,n,U(su,ZERO));
 return E(IMP(AND(U(nat,n),IN(i,n)),EQ(A(rotate,i,PAIR(n,k)),A(prev,i,PAIR(ZERO,PAIR(n,ZERO))))));
}

Symbol four_color_discharge_reflect_indexed_row_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol reflect=four_color_discharge_require(s,DR_REFLECT),at=four_color_structure_require(s,SC_AT),
  len=require_list_length(s),prev=four_color_quiz_match_require(s,QM_PREV);
 const DefinitionExpr *n=U(len,R(X)),*data=PAIR(ZERO,PAIR(n,ZERO));
 Symbol index=Y;
 for(unsigned j=0;j<5;++j)index=E(A(prev,R(index),data));
 const DefinitionExpr *source=A(at,R(X),R(index)),*output=A(at,U(reflect,R(X)),R(Y));
 return E(IMP(IN(R(Y),n),AND(IN(R(index),n),EQ(output,source))));
}

Symbol four_color_discharge_reflect_valid_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol reflect=four_color_discharge_require(s,DR_REFLECT),valid=four_color_discharge_require(s,DR_VALID);
 return E(IMP(U(valid,R(X)),U(valid,U(reflect,R(X)))));
}

Symbol four_color_discharge_cyclic_predecessor_inverse_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol prev=four_color_quiz_match_require(s,QM_PREV),next=four_color_quiz_match_require(s,QM_NEXT),nat=require_natural(s);
 const DefinitionExpr *data=PAIR(ZERO,PAIR(R(X),ZERO)),*k=A(next,R(Y),data);
 return E(IMP(AND(U(nat,R(X)),IN(R(Y),R(X))),EQ(A(prev,k,data),R(Y))));
}

Symbol four_color_discharge_prefix_face_advance_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol prefix=require_map_degree_prefix(s),nat=require_natural(s),at=require_graph_apply(s),face=require_map_face(s);
 const DefinitionExpr *m=P0(R(Y)),*a=P1(R(Y)),*f=U(face,m),*next=A(at,f,a);
 const DefinitionExpr *from=P0(A(prefix,R(X),PAIR(m,next))),*to=A(at,f,P0(A(prefix,R(X),R(Y))));
 return E(IMP(U(nat,R(X)),EQ(from,to)));
}

Symbol four_color_discharge_prefix_predecessor_site_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol prefix=require_map_degree_prefix(s),at=require_graph_apply(s),face=require_map_face(s),valid=require_is_finite_map(s),
  darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  prev=four_color_quiz_match_require(s,QM_PREV);
 const DefinitionExpr *m=P0(R(Y)),*a=P1(R(Y)),*f=U(face,m),*next=A(at,f,a);
 const DefinitionExpr *here=A(orbit,m,a),*n=U(card,here),*data=PAIR(ZERO,PAIR(n,ZERO)),*i=A(prev,R(X),data);
 const DefinitionExpr *source=P0(A(prefix,R(X),R(Y))),*target=P0(A(prefix,i,PAIR(m,next)));
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(a,U(darts,m))),IN(R(X),n));
 const DefinitionExpr *advance=AND(IN(next,U(darts,m)),EQ(A(orbit,m,next),here));
 return E(IMP(guard,AND(advance,AND(IN(i,n),EQ(target,source)))));
}

/* Left-hand part is five right rotations. The right-hand anchor is five
 * ordinary face steps from the original live dart. */
Symbol four_color_discharge_reflect_fit_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol tilt=four_color_discharge_require(s,DR_REFLECT),part=four_color_discharge_require(s,DR_VALID),
  valid=require_is_finite_map(s),at=require_graph_apply(s),face=require_map_face(s),darts=require_map_darts(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),len=require_list_length(s),fit=require_discharge_map_exact_fit(s);
 Symbol point=E(P1(R(Y)));
 const DefinitionExpr *m=P0(R(Y)),*a=P1(R(Y)),*f=U(face,m),*n=U(card,A(orbit,m,a));
 for(unsigned j=0;j<5;++j)point=E(A(at,f,R(point)));
 const DefinitionExpr *guard=AND(AND(U(valid,m),IN(a,U(darts,m))),AND(U(part,R(X)),EQ(U(len,R(X)),n)));
 return E(IMP(guard,EQ(A(fit,U(tilt,R(X)),R(Y)),A(fit,R(X),PAIR(m,R(point))))));
}

/* Y is a live original dart. The mirrored hat is read one inverse face
 * step earlier on the original face. */
Symbol four_color_map_discharge_mirror_rays_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s),edge=require_map_edge(s),face=require_map_face(s),at=require_graph_apply(s),
  card=require_nat_cardinality(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *m=R(X),*r=U(mirror,m),*x=R(Y),*e=U(edge,m),*f=U(face,m),*e2=U(edge,r),*f2=U(face,r);
 const DefinitionExpr *spoke=A(at,e,x),*other=A(at,e2,x),*prev=A(at,f2,x),*entry=A(at,e2,prev);
 const DefinitionExpr *hat=A(at,e,A(at,f,A(at,f,spoke))),*hat2=A(at,e2,A(at,f2,A(at,f2,entry)));
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
 const DefinitionExpr *spokes=EQ(U(card,A(orbit,r,other)),U(card,A(orbit,m,spoke)));
 const DefinitionExpr *hats=EQ(U(card,A(orbit,r,hat2)),U(card,A(orbit,m,hat)));
 return E(IMP(guard,AND(spokes,hats)));
}

/* X=(map,anchor), Y=bounded index. */
Symbol four_color_map_discharge_mirror_cycle_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),
  darts=require_map_darts(s),face=require_map_face(s),orbit=require_map_face_orbit(s),at=require_graph_apply(s),
  card=require_nat_cardinality(s),cycle=require_map_face_cycle(s),list=require_to_list(s),reverse=require_color_reverse_index(s);
 const DefinitionExpr *m=V0,*a=V1,*r=U(mirror,m),*prev=A(at,U(face,r),a),*n=U(card,A(orbit,m,a));
 const DefinitionExpr *geometry=AND(AND(U(valid,m),U(plain,m)),IN(a,U(darts,m)));
 const DefinitionExpr *original=A(at,U(list,A(cycle,m,a)),R(Y)),*reflected=A(at,U(list,A(cycle,r,prev)),A(reverse,n,R(Y)));
 return E(IMP(AND(geometry,IN(R(Y),n)),EQ(reflected,original)));
}

/* X=(map,dart), Y=one less than the mirror fan step. */
Symbol four_color_map_discharge_mirror_fan_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),
  darts=require_map_darts(s),edge=require_map_edge(s),orbit=require_map_face_orbit(s),at=require_graph_apply(s),
  card=require_nat_cardinality(s),prefix=require_map_degree_prefix(s),rev=require_color_reverse_index(s),
  succ=require_successor(s);
 const DefinitionExpr *m=V0,*x=V1,*r=U(mirror,m),*e=U(edge,m),*er=U(edge,r);
 const DefinitionExpr *a=A(at,e,x),*ar=A(at,er,x),*n=U(card,A(orbit,m,a));
 const DefinitionExpr *geometry=AND(AND(U(valid,m),U(plain,m)),IN(x,U(darts,m)));
 const DefinitionExpr *reflected=A(at,er,P0(A(prefix,U(succ,R(Y)),PAIR(r,ar))));
 const DefinitionExpr *original=A(at,e,P0(A(prefix,A(rev,n,R(Y)),PAIR(m,a))));
 return E(IMP(AND(geometry,IN(R(Y),n)),EQ(U(card,A(orbit,r,reflected)),U(card,A(orbit,m,original)))));
}

/* X=part length, Y=output sector. */
Symbol four_color_discharge_mirror_indices_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol sub=four_color_structure_require(s,SC_SUB),add=four_color_structure_require(s,SC_ADD),
  lt=four_color_structure_require(s,SC_LT),next=require_natural_successor(s),nat=require_natural(s),
  rev=require_color_reverse_index(s),go=four_color_quiz_match_require(s,QM_NEXT);
 const DefinitionExpr *n=R(X),*i=R(Y),*one=U(next,ZERO),*j=A(sub,A(sub,n,one),i),*r=A(rev,n,i);
 const DefinitionExpr *step=A(add,j,one),*native=ITE(A(lt,step,n),step,ZERO);
 return E(IMP(AND(U(nat,n),IN(i,n)),AND(EQ(j,r),EQ(native,A(go,r,PAIR(ZERO,PAIR(n,ZERO)))))));
}

/* X=part, Y=output sector. The five fields are the native constructor
 * output before any validity or fitting result is applied. */
Symbol four_color_discharge_mirror_fields_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol row=four_color_discharge_require(s,DR_MIRROR_ROW),at=four_color_structure_require(s,SC_AT),
  add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),
  lt=four_color_structure_require(s,SC_LT),len=require_list_length(s),nat=require_to_nat(s),next=require_natural_successor(s);
 Symbol number[6]={o.zero};
 for(unsigned i=1;i<6;++i)number[i]=definition_unary(s,next,number[i-1]);
 const DefinitionExpr *n=U(len,R(X)),*one=R(number[1]),*j=A(sub,A(sub,n,one),R(Y));
 const DefinitionExpr *step=A(add,j,one),*k=ITE(A(lt,step,n),step,ZERO);
 const DefinitionExpr *src=A(at,R(X),j),*neighbor=A(at,R(X),k),*tag=U(nat,P0(src));
 const DefinitionExpr *from=P1(src),*item=A(at,A(row,R(Y),R(X)),ZERO),*fields=P1(item);
 const DefinitionExpr *free=PAIR(R(number[5]),ZERO);
 Symbol value[5]={E(A(at,from,ZERO)),E(A(at,P1(neighbor),one))};
 const DefinitionExpr *position[3]={A(add,tag,one),tag,A(sub,tag,one)};
 for(unsigned i=2;i<5;++i)value[i]=E(ITE(NOT(A(lt,tag,R(number[i-1]))),A(at,from,position[i-2]),free));
 Symbol proofs=E(EQ(A(at,fields,R(number[4])),R(value[4])));
 for(unsigned i=4;i-->0;)proofs=E(AND(EQ(A(at,fields,R(number[i])),R(value[i])),R(proofs)));
 return E(AND(EQ(P0(item),tag),AND(EQ(U(len,fields),R(number[5])),R(proofs))));
}

Symbol four_color_discharge_mirror_row_valid_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol part=four_color_discharge_require(s,DR_VALID),row=four_color_discharge_require(s,DR_MIRROR_ROW),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),len=require_list_length(s);
 const DefinitionExpr *item=A(at,A(row,R(Y),R(X)),ZERO);
 return E(IMP(AND(U(part,R(X)),IN(R(Y),U(len,R(X)))),U(valid,item)));
}
Symbol four_color_discharge_mirror_valid_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol part=four_color_discharge_require(s,DR_VALID),mirror=four_color_discharge_require(s,DR_MIRROR);
 return E(IMP(U(part,R(X)),U(part,U(mirror,R(X)))));
}

/* X=valid typed part, Y=(minimal map, live anchor). */
Symbol four_color_map_discharge_mirror_fit_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s),face=require_map_face(s),orbit=require_map_face_orbit(s),at=require_graph_apply(s),
  card=require_nat_cardinality(s),len=require_list_length(s),fit=require_discharge_map_exact_fit(s),
  part_valid=four_color_discharge_require(s,DR_VALID),mirror_part=four_color_discharge_require(s,DR_MIRROR);
 const DefinitionExpr *m=P0(R(Y)),*a=P1(R(Y)),*r=U(mirror,m),*back=A(at,U(face,r),a);
 const DefinitionExpr *actual=AND(U(valid,m),AND(U(minimal,m),IN(a,U(darts,m))));
 const DefinitionExpr *size=EQ(U(len,R(X)),U(card,A(orbit,m,a)));
 const DefinitionExpr *q=A(fit,U(mirror_part,R(X)),R(Y)),*p=A(fit,R(X),PAIR(r,back));
 return E(IMP(AND(actual,AND(U(part_valid,R(X)),size)),EQ(q,p)));
}

Symbol four_color_discharge_comparison_rows_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol cmp=four_color_discharge_require(s,DR_CMP),sector=four_color_discharge_require(s,DR_CMP_SECTOR),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT),su=require_natural_successor(s);
 Symbol one=definition_unary(s,su,o.zero),two=definition_unary(s,su,one);
 const DefinitionExpr *n=U(len,R(Y)),*sizes=EQ(U(len,R(X)),n),*subset=EQ(A(cmp,R(X),R(Y)),R(two));
 const DefinitionExpr *left=A(at,L(R(X)),B),*right=A(at,L(R(Y)),B);
 return E(IMP(AND(sizes,subset),AI(IN(B,L(n)),EQ(A(sector,left,right),R(two)))));
}

Symbol four_color_discharge_comparison_minimum_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol lt=four_color_structure_require(s,SC_LT),su=require_natural_successor(s);
 Symbol one=definition_unary(s,su,o.zero),two=definition_unary(s,su,one),three=definition_unary(s,su,two);
 const DefinitionExpr *x=R(X),*y=R(Y),*value=ITE(A(lt,x,y),x,y);
 const DefinitionExpr *size=AND(IN(x,R(three)),IN(y,R(three)));
 const DefinitionExpr *exact=IMP(EQ(value,R(two)),AND(EQ(x,R(two)),EQ(y,R(two))));
 return E(IMP(size,AND(IN(value,R(three)),exact)));
}

Symbol four_color_discharge_comparison_sector_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol cmp=four_color_discharge_require(s,DR_CMP_SECTOR),sub=four_color_parts_require(s,PT_SUBSET),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  nat=require_to_nat(s),su=require_natural_successor(s),index[5]={o.zero};
 for(unsigned j=1;j<5;++j)index[j]=definition_unary(s,su,index[j-1]);
 const DefinitionExpr *a=R(X),*b=R(Y),*ta=U(nat,P0(a)),*tb=U(nat,P0(b));
 Symbol fields[5];
 for(unsigned j=0;j<5;++j){
  const DefinitionExpr *subset=A(sub,A(at,P1(a),R(index[j])),A(at,P1(b),R(index[j])));
  fields[j]=j<2?E(subset):E(IMP(NOT(A(lt,tb,R(index[j-1]))),AND(EQ(ta,tb),subset)));
 }
 Symbol all=fields[4];
 for(unsigned j=4;j-->0;)all=E(AND(R(fields[j]),R(all)));
 return E(IMP(EQ(A(cmp,a,b),R(index[2])),R(all)));
}

/* X=(source sector,target sector), Y=(bounded field,degree). */
Symbol four_color_discharge_comparison_cell_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol cmp=four_color_discharge_require(s,DR_CMP_SECTOR),has=four_color_parts_require(s,PT_CONTAINS),
  decode=require_discharge_box_sector(s),at=four_color_structure_require(s,SC_AT),su=require_natural_successor(s);
 Symbol index[6]={o.zero};
 for(unsigned j=1;j<6;++j)index[j]=definition_unary(s,su,index[j-1]);
 const DefinitionExpr *a=V0,*b=V1,*k=P0(R(Y)),*degree=P1(R(Y));
 const DefinitionExpr *left=A(at,U(decode,a),k),*right=A(at,U(decode,b),k);
 const DefinitionExpr *test=EQ(A(cmp,a,b),R(index[2]));
 return E(IMP(AND(test,AND(IN(k,R(index[5])),A(has,left,degree))),A(has,right,degree)));
}

/* X=(source part,target part), Y=the common observation word. */
Symbol four_color_discharge_comparison_box_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol cmp=four_color_discharge_require(s,DR_CMP),decode=four_color_discharge_require(s,DR_BOX),
  fit=four_color_parts_require(s,PT_FIT),len=require_list_length(s),su=require_natural_successor(s);
 Symbol one=definition_unary(s,su,o.zero),two=definition_unary(s,su,one);
 const DefinitionExpr *a=V0,*b=V1,*fits=A(fit,U(decode,a),R(Y));
 const DefinitionExpr *checks=AND(EQ(U(len,a),U(len,b)),EQ(A(cmp,a,b),R(two)));
 return E(IMP(AND(checks,fits),A(fit,U(decode,b),R(Y))));
}

static Symbol fit_row(DefinitionState *s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),fit=require_discharge_map_exact_fit(s);
 return E(A(fit,A(at,P0(R(Y)),R(X)),P1(R(Y))));
}
GET(require_map_discharge_fit_row,"mapDischargeFitRow",2,fit_row)
static Symbol fit_count(DefinitionState *s){
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),row=require_map_discharge_fit_row(s),succ=require_natural_successor(s);
 return E(A(rec,PAIR(ZERO,R(X)),ITE(A(row,P0(B),L(R(Y))),U(succ,P1(B)),P1(B))));
}
GET(require_map_discharge_fit_count,"mapDischargeFitCount",2,fit_count)

static Symbol part_list_count(DefinitionState*s){
 Operations o=operations(s);Symbol count=require_map_discharge_fit_count(s),len=require_list_length(s);
 return E(A(count,U(len,R(X)),PAIR(R(X),R(Y))));
}
GET(require_map_discharge_part_list_count,"mapDischargePartListCount",2,part_list_count)

static Symbol map_part_list_count_constructor(DefinitionState *s,bool append){
 Operations o=operations(s);Symbol count=require_map_discharge_part_list_count(s),
  fit=require_discharge_map_exact_fit(s),op=append?require_list_concat(s):require_list_cons(s),
  add=four_color_structure_require(s,SC_ADD),next=require_natural_successor(s);
 const DefinitionExpr *rest=A(count,V1,R(Y)),*value=append?A(add,A(count,V0,R(Y)),rest):ITE(A(fit,V0,R(Y)),U(next,rest),rest);
 return E(EQ(A(count,A(op,V0,V1),R(Y)),value));
}
Symbol four_color_discharge_count_concat_body(DefinitionState *s){return map_part_list_count_constructor(s,true);}
Symbol four_color_discharge_count_cons_body(DefinitionState *s){return map_part_list_count_constructor(s,false);}

Symbol four_color_discharge_count_empty_body(DefinitionState *s){
 Operations o=operations(s);Symbol count=require_map_discharge_part_list_count(s);
 return E(EQ(A(count,ZERO,R(Y)),ZERO));
}

Symbol four_color_discharge_comparison_map_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol cmp=four_color_discharge_require(s,DR_CMP),fit=require_discharge_map_exact_fit(s),
  norm=require_to_discharge_part(s),len=require_list_length(s),su=require_natural_successor(s);
 Symbol one=definition_unary(s,su,o.zero),two=definition_unary(s,su,one);
 const DefinitionExpr *a=V0,*b=V1,*point=R(Y),*normal=AND(EQ(U(norm,a),a),EQ(U(norm,b),b));
 const DefinitionExpr *compare=AND(EQ(U(len,a),U(len,b)),EQ(A(cmp,a,b),R(two)));
 return E(IMP(AND(normal,AND(compare,A(fit,a,point))),A(fit,b,point)));
}

/* X=(left map,right map), Y=(part,anchor). */
Symbol four_color_map_discharge_fit_selectors_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),fit=require_discharge_map_exact_fit(s);
 const DefinitionExpr *a=V0,*b=V1,*p=P0(R(Y)),*root=P1(R(Y));
 const DefinitionExpr *guard=AND(EQ(U(darts,a),U(darts,b)),AND(EQ(U(edge,a),U(edge,b)),EQ(U(face,a),U(face,b))));
 return E(IMP(guard,EQ(A(fit,p,PAIR(a,root)),A(fit,p,PAIR(b,root)))));
}

Symbol four_color_discharge_mirror_field_pairs_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),
  darts=require_map_darts(s),edge=require_map_edge(s),face=require_map_face(s),inverse=require_inverse(s);
 const DefinitionExpr *x=R(X),*r=U(mirror,x),*rr=U(mirror,r),*f=U(face,x),*h=U(face,r);
 const DefinitionExpr *ar=EQ(U(darts,r),U(darts,x)),*er=EQ(U(edge,r),U(edge,x));
 const DefinitionExpr *opposite=AND(EQ(h,U(inverse,f)),EQ(f,U(inverse,h)));
 const DefinitionExpr *same=AND(EQ(U(darts,rr),U(darts,x)),AND(EQ(U(edge,rr),U(edge,x)),EQ(U(face,rr),f)));
 return E(IMP(AND(U(valid,x),U(plain,x)),AND(AND(ar,AND(er,opposite)),same)));
}

static Symbol mirror_block_outgoing_site(DefinitionState *s,Symbol m,Symbol x){
 Operations o=operations(s);Symbol at=require_graph_apply(s),face=require_map_face(s),inverse=require_inverse(s);
 const DefinitionExpr *back=U(inverse,U(face,R(m)));
 return E(A(at,back,A(at,back,R(x))));
}

Symbol four_color_discharge_mirror_block_sites_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),
  darts=require_map_darts(s),face=require_map_face(s),at=require_graph_apply(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 Symbol map[2]={X,definition_unary(s,mirror,X)},root[2],advanced[2],step[2];
 for(unsigned j=0;j<2;++j){
  root[j]=mirror_block_outgoing_site(s,map[j],Y);
  advanced[j]=root[j];step[j]=definition_unary(s,face,map[j]);
  for(unsigned k=0;k<5;++k)advanced[j]=E(A(at,R(step[j]),R(advanced[j])));
 }
 Symbol twice=definition_unary(s,mirror,map[1]);
 const DefinitionExpr *m=R(X),*r=R(map[1]),*a=R(root[0]),*b=R(root[1]);
 const DefinitionExpr *old=U(card,A(orbit,m,a)),*new=U(card,A(orbit,r,b));
 const DefinitionExpr *f=A(at,R(step[1]),R(advanced[0])),*back=A(at,U(face,R(twice)),R(advanced[1]));
 const DefinitionExpr *guard=AND(AND(U(valid,m),U(plain,m)),IN(R(Y),U(darts,m)));
 const DefinitionExpr *live=AND(IN(a,U(darts,m)),IN(b,U(darts,r)));
 return E(IMP(guard,AND(live,AND(EQ(new,old),AND(EQ(f,b),EQ(back,a))))));
}

/* X=(map,dart), Y=valid base part. Both sites use the native outgoing
 * inverse-square anchor, preserving the original index multiplicity. */
Symbol four_color_discharge_mirror_block_fit_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s),typed=four_color_discharge_require(s,DR_VALID),
  flip=four_color_discharge_require(s,DR_MIRROR),rotate=four_color_discharge_require(s,DR_REFLECT),
  fit=require_discharge_map_exact_fit(s);
 Symbol m=E(V0),x=E(V1),r=definition_unary(s,mirror,m);
 Symbol a=mirror_block_outgoing_site(s,m,x),b=mirror_block_outgoing_site(s,r,x);
 const DefinitionExpr *p=R(Y),*q=U(rotate,U(flip,p)),*first=PAIR(R(m),R(a)),*second=PAIR(R(r),R(b));
 const DefinitionExpr *inputs=AND(U(valid,R(m)),AND(U(minimal,R(m)),IN(R(x),U(darts,R(m)))));
 const DefinitionExpr *one=EQ(A(fit,q,first),A(fit,p,second)),*two=EQ(A(fit,p,first),A(fit,q,second));
 return E(IMP(AND(inputs,U(typed,p)),AND(one,two)));
}

/* X=(map,dart), Y=(base catalog,position). The counted word is the
 * actual one-or-two-entry native block at that position. */
Symbol four_color_discharge_mirror_block_count_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s),typed=four_color_discharge_require(s,DR_VALID),at=four_color_structure_require(s,SC_AT),
  row=four_color_discharge_require(s,DR_SYM_ROW),count=require_map_discharge_part_list_count(s);
 Symbol m=E(V0),x=E(V1),r=definition_unary(s,mirror,m);
 Symbol a=mirror_block_outgoing_site(s,m,x),b=mirror_block_outgoing_site(s,r,x);
 const DefinitionExpr *base=P0(R(Y)),*index=P1(R(Y)),*p=A(at,base,index),*block=A(row,index,base);
 const DefinitionExpr *inputs=AND(U(valid,R(m)),AND(U(minimal,R(m)),IN(R(x),U(darts,R(m)))));
 return E(IMP(AND(inputs,U(typed,p)),EQ(A(count,block,PAIR(R(m),R(a))),A(count,block,PAIR(R(r),R(b))))));
}

/* X=(map,dart), Y=(base catalog,number of valid positions in the prefix). */
Symbol four_color_discharge_sym_prefix_count_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s),typed=four_color_discharge_require(s,DR_VALID),at=four_color_structure_require(s,SC_AT),
  fold=four_color_discharge_require(s,DR_SYM_ALL),count=require_map_discharge_part_list_count(s),nat=require_natural(s);
 Symbol m=E(V0),x=E(V1),r=definition_unary(s,mirror,m);
 Symbol a=mirror_block_outgoing_site(s,m,x),b=mirror_block_outgoing_site(s,r,x);
 const DefinitionExpr *base=P0(R(Y)),*n=P1(R(Y)),*word=A(fold,n,base);
 const DefinitionExpr *inputs=AND(U(valid,R(m)),AND(U(minimal,R(m)),IN(R(x),U(darts,R(m)))));
 const DefinitionExpr *good=AI(IN(B,L(n)),U(typed,A(at,L(base),B)));
 return E(IMP(AND(inputs,AND(U(nat,n),good)),EQ(A(count,word,PAIR(R(m),R(a))),A(count,word,PAIR(R(r),R(b))))));
}

Symbol four_color_discharge_outgoing_native_count_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol sym=four_color_discharge_require(s,DR_SYM),base=require_discharge_base_rules(s),
  count=require_map_discharge_part_list_count(s),out=require_map_discharge_outgoing(s);
 Symbol anchor=mirror_block_outgoing_site(s,X,Y);
 return E(EQ(A(out,R(X),R(Y)),A(count,U(sym,R(base)),PAIR(R(X),R(anchor)))));
}

Symbol four_color_discharge_outgoing_mirror_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  mirror=require_map_mirror(s),out=require_map_discharge_outgoing(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*q=U(mirror,m);
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,U(darts,m))));
 return E(IMP(guard,EQ(A(out,q,x),A(out,m,x))));
}

Symbol four_color_discharge_fit_count_cardinality_body(DefinitionState *s){
 Operations o=operations(s);Symbol count=require_map_discharge_fit_count(s),row=require_map_discharge_fit_row(s),
  nat=require_natural(s),card=require_cardinality(s),select=require_select(s);
 return E(IMP(U(nat,R(X)),EQ(A(count,R(X),R(Y)),U(card,SELECT(R(X),A(row,B,L(R(Y))))))));
}
Symbol four_color_discharge_fit_count_natural_body(DefinitionState *s){
 Operations o=operations(s);Symbol count=require_map_discharge_fit_count(s),nat=require_natural(s);
 return E(IMP(U(nat,R(X)),U(nat,A(count,R(X),R(Y)))));
}
Symbol four_color_map_discharge_outgoing_indices_body(DefinitionState *s) {
 Operations o=operations(s);Symbol base=require_discharge_base_rules(s),sym=four_color_discharge_require(s,DR_SYM),
  out=require_map_discharge_outgoing(s),row=require_map_discharge_fit_row(s),
  len=require_list_length(s),face=require_map_face(s),inverse=require_inverse(s),at=require_graph_apply(s),
  card=require_cardinality(s),select=require_select(s);
 const DefinitionExpr *back=U(inverse,U(face,R(X))),*anchor=A(at,back,A(at,back,R(Y)));
 const DefinitionExpr *rules=U(sym,R(base)),*data=PAIR(rules,PAIR(R(X),anchor));
 return E(EQ(R(out),U(card,SELECT(U(len,rules),A(row,B,L(data))))));
}
Symbol four_color_map_discharge_outgoing_natural_body(DefinitionState *s) {
 return E(U(require_natural(s),R(require_map_discharge_outgoing(s))));
}
Symbol four_color_map_discharge_outgoing_anchor_body(DefinitionState *s) {
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),face=require_map_face(s),
  inverse=require_inverse(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *back=U(inverse,U(face,R(X))),*anchor=A(at,back,A(at,back,R(Y))),*D=U(darts,R(X));
 const DefinitionExpr *guard=AND(U(valid,R(X)),IN(R(Y),D));
 return E(IMP(guard,AND(IN(anchor,D),EQ(A(orbit,R(X),anchor),A(orbit,R(X),R(Y))))));
}
Symbol four_color_discharge_map_exact_fit_observations_body(DefinitionState *s){
 Operations o=operations(s);Symbol exact=require_discharge_map_exact_fit(s),normalize=require_to_discharge_part(s),
  len=require_list_length(s),obs=require_map_degree_observations(s),fit=four_color_parts_require(s,PT_FIT),
  decode=four_color_discharge_require(s,DR_BOX),card=require_nat_cardinality(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *part=U(normalize,R(X)),*n=U(len,part),*map=P0(R(Y)),*anchor=P1(R(Y));
 const DefinitionExpr *size=U(card,A(orbit,map,anchor)),*observed=A(obs,map,PAIR(anchor,n));
 return E(EQ(R(exact),AND(EQ(size,n),A(fit,U(decode,part),observed))));
}
/* X=(rule,(map,anchor)), Y=(sector,cell). Read the decoded row at the
 * corresponding face-cycle dart and its actual degree observation. */
Symbol four_color_discharge_map_fit_sector_body(DefinitionState *s){
 Operations o=operations(s);Symbol exact=require_discharge_map_exact_fit(s),normalize=require_to_discharge_part(s),
  len=require_list_length(s),darts=require_map_darts(s),row=four_color_discharge_require(s,DR_BOX_ROW),
  has=four_color_parts_require(s,PT_CONTAINS),cycle=require_map_face_cycle(s),sector=require_map_degree_sector(s),
  at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),list=require_to_list(s),
  next=require_natural_successor(s),five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *part=U(normalize,V0),*map=P0(V1),*anchor=P1(V1),*j=P0(R(Y)),*k=P1(R(Y));
 const DefinitionExpr *n=U(len,part),*origin=A(at,U(list,A(cycle,map,anchor)),j);
 const DefinitionExpr *degree=A(at,U(list,A(sector,map,origin)),k);
 const DefinitionExpr *guard=AND(IN(anchor,U(darts,map)),AND(A(exact,V0,V1),AND(IN(j,n),IN(k,R(five)))));
 return E(IMP(guard,A(has,A(read,A(row,j,part),k),degree)));
}
/* Reanchor after crossing the edge whose first outgoing rule anchor is Y. */
static Symbol converse_anchor(DefinitionState *s){
 Symbol face=require_map_face(s),edge=require_map_edge(s),
  inv=require_inverse(s),at=require_graph_apply(s);
 const DefinitionExpr *f=U(face,R(X)),*back=U(inv,f);
 const DefinitionExpr *mate=A(at,U(edge,R(X)),A(at,f,A(at,f,R(Y))));
 return E(A(at,back,A(at,back,mate)));
}
GET(require_map_discharge_converse_anchor,"mapDischargeConverseAnchor",2,converse_anchor)
Symbol four_color_map_discharge_converse_anchor_body(DefinitionState *s){
 Operations o=operations(s);Symbol mate_anchor=require_map_discharge_converse_anchor(s),
  valid=require_is_finite_map(s),darts=require_map_darts(s),face=require_map_face(s),
  edge=require_map_edge(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *f=U(face,R(X)),*mate=A(at,U(edge,R(X)),A(at,f,A(at,f,R(Y))));
 const DefinitionExpr *D=U(darts,R(X)),*anchor=R(mate_anchor);
 return E(IMP(AND(U(valid,R(X)),IN(R(Y),D)),
  AND(IN(mate,D),AND(IN(anchor,D),EQ(A(orbit,R(X),anchor),A(orbit,R(X),mate))))));
}
Symbol four_color_discharge_part_positive_body(DefinitionState *s){
 Operations o=operations(s);Symbol normalized=require_to_discharge_part(s),len=require_list_length(s),
  valid=four_color_discharge_require(s,DR_VALID),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *p=U(normalized,R(X));
 const DefinitionExpr *guard=NOT(EQ(U(len,p),ZERO));
 return E(IMP(guard,AND(EQ(p,R(X)),U(round,U(valid,R(X))))));
}
Symbol four_color_discharge_valid_sector_body(DefinitionState *s){
 Operations o=operations(s);Symbol len=require_list_length(s),valid=four_color_discharge_require(s,DR_VALID),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),
  round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *guard=AND(U(round,U(valid,R(X))),IN(R(Y),U(len,R(X))));
 return E(IMP(guard,U(round,U(sector,A(at,R(X),R(Y))))));
}
/* The c5 range selector has only two nondefault cases. */
Symbol four_color_discharge_converse_spoke_range_body(DefinitionState *s){
 Operations o=operations(s);Symbol next=require_natural_successor(s),len=require_list_length(s),
  lt=four_color_structure_require(s,SC_LT),read=four_color_structure_require(s,SC_AT),
  get=four_color_discharge_require(s,DR_SECTOR_AT),sector=four_color_discharge_require(s,DR_SECTOR_VALID),
  conv=four_color_discharge_require(s,DR_CONVERSE),has=four_color_parts_require(s,PT_CONTAINS),
  round=definition_symbol(s,"ite.RoundBool"),n[6]={o.zero};
 for(unsigned j=1;j<6;++j)n[j]=definition_unary(s,next,n[j-1]);
 const DefinitionExpr *row=A(get,R(X),R(n[2])),*spoke=A(read,P1(row),ZERO),*free=PAIR(R(n[5]),ZERO);
 const DefinitionExpr *guard=AND(NOT(A(lt,U(len,R(X)),R(n[3]))),
  AND(U(round,U(sector,row)),AND(A(has,spoke,R(Y)),A(has,free,R(Y)))));
 return E(IMP(guard,A(has,P0(U(conv,R(X))),R(Y))));
}
static Symbol discharge_converse_range(DefinitionState *s,bool minimal_map){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  mate=require_map_discharge_converse_anchor(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),
  exact=require_discharge_map_exact_fit(s),card=require_nat_cardinality(s),
  conv=four_color_discharge_require(s,DR_CONVERSE),fits=four_color_parts_require(s,PT_CONTAINS);
 const DefinitionExpr *map=P0(R(Y)),*a=P1(R(Y)),*b=A(mate,map,a);
 const DefinitionExpr *d=U(card,A(orbit,map,b)),*live=IN(a,U(darts,map)),*match=A(exact,R(X),R(Y));
 Symbol case_data;
 if(minimal_map)case_data=E(AND(U(minimal,map),AND(live,match)));
 else{
  Symbol four=four_color_replacement_ordinal(s,4);
  const DefinitionExpr *lower=AND(IN(R(four),U(card,A(orbit,map,a))),IN(R(four),d));
  case_data=E(AND(live,AND(match,lower)));
 }
 return E(IMP(AND(U(valid,map),R(case_data)),A(fits,P0(U(conv,R(X))),d)));
}
Symbol four_color_discharge_converse_range_body(DefinitionState *s){return discharge_converse_range(s,false);}
Symbol four_color_map_discharge_converse_range_body(DefinitionState *s){return discharge_converse_range(s,true);}
/* X=(map,anchor), Y=(spoke,hat). The other cells are unbounded. */
Symbol four_color_discharge_plain_sector_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol sector=require_map_degree_sector(s),decode=require_discharge_box_sector(s),
  plain=require_discharge_plain_sector(s),fit=four_color_parts_require(s,PT_FIT),fits=four_color_parts_require(s,PT_CONTAINS),
  card=require_nat_cardinality(s),orbit=require_map_face_orbit(s),
  at=require_graph_apply(s),edge=require_map_edge(s),face=require_map_face(s);
 const DefinitionExpr *m=V0,*a=V1,*e=U(edge,m),*f=U(face,m),*spoke=A(at,e,a);
 const DefinitionExpr *hat=A(at,e,A(at,f,A(at,f,spoke)));
 const DefinitionExpr *good=AND(A(fits,P0(R(Y)),U(card,A(orbit,m,spoke))),
  A(fits,P1(R(Y)),U(card,A(orbit,m,hat))));
 return E(IMP(good,A(fit,U(decode,A(plain,P0(R(Y)),P1(R(Y)))),A(sector,m,a))));
}

Symbol four_color_discharge_sector_in_range_body(DefinitionState *s){
 Operations o=operations(s);Symbol len=require_list_length(s),row=four_color_discharge_require(s,DR_SECTOR_AT),
  at=four_color_structure_require(s,SC_AT);
 return E(IMP(IN(R(Y),U(len,R(X))),EQ(A(row,R(X),R(Y)),A(at,R(X),R(Y)))));
}
Symbol four_color_discharge_sector_fields_body(DefinitionState *s){
 Operations o=operations(s);Symbol row=require_discharge_box_sector(s),at=four_color_structure_require(s,SC_AT),
  next=require_natural_successor(s),norm=require_to_nat(s),lt=four_color_structure_require(s,SC_LT),
  fields[5],raw[5]={o.zero};
 for(unsigned i=1;i<5;++i)raw[i]=definition_unary(s,next,raw[i-1]);
 for(unsigned i=0;i<5;++i){
  Symbol read=E(EQ(A(at,U(row,R(X)),R(raw[i])),A(at,P1(R(X)),R(raw[i]))));
  fields[i]=i<2?read:E(IMP(NOT(A(lt,U(norm,P0(R(X))),R(raw[i-1]))),R(read)));
 }
 Symbol result=fields[4];
 for(unsigned i=4;i-->0;)result=E(AND(R(fields[i]),R(result)));
 return result;
}
Symbol four_color_discharge_fit_source_rule_body(DefinitionState *s){
 Operations o=operations(s);Symbol norm=require_to_discharge_part(s),fit=require_discharge_map_exact_fit(s),
  len=require_list_length(s),card=require_nat_cardinality(s),orbit=require_map_face_orbit(s),
  round=definition_symbol(s,"ite.RoundBool"),valid=four_color_discharge_require(s,DR_VALID);
 Symbol four=four_color_replacement_ordinal(s,4);
 const DefinitionExpr *size=U(card,A(orbit,P0(R(Y)),P1(R(Y))));
 const DefinitionExpr *guard=AND(A(fit,R(X),R(Y)),IN(R(four),size));
 const DefinitionExpr *source=AND(EQ(U(norm,R(X)),R(X)),U(round,U(valid,R(X))));
 return E(IMP(guard,AND(EQ(U(len,R(X)),size),source)));
}
/* The c5 suffix starts at F^2(E(F^2(a))). Its first hat is supplied by c4. */
static Symbol discharge_converse_c5_fit(DefinitionState *s,bool minimal_map){
 Operations o=operations(s);Symbol raw_fit=require_map_discharge_raw_fit(s),c5=four_color_discharge_require(s,DR_C5),
  exact=require_discharge_map_exact_fit(s),has=four_color_parts_require(s,PT_CONTAINS),
  at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
  card=require_nat_cardinality(s),orbit=require_map_face_orbit(s),darts=require_map_darts(s);
 const DefinitionExpr *m=P0(V1),*a=P1(V1),*e=U(edge,m),*f=U(face,m);
 const DefinitionExpr *eff=A(at,e,A(at,f,A(at,f,a))),*x5=A(at,f,A(at,f,eff));
 const DefinitionExpr *x6=A(at,f,x5),*x7=A(at,f,x6);
 const DefinitionExpr *h5=A(at,e,A(at,f,A(at,f,A(at,e,x5))));
 const DefinitionExpr *h6=A(at,e,A(at,f,A(at,f,A(at,e,x6))));
 const DefinitionExpr *h7=A(at,e,A(at,f,A(at,f,A(at,e,x7))));
 const DefinitionExpr *fit=A(exact,V0,V1),*live=IN(a,U(darts,m)),*hat=A(has,R(Y),U(card,A(orbit,m,h5)));
 Symbol geometry;
 if(minimal_map)geometry=E(AND(U(require_is_finite_map(s),m),U(require_map_minimal_counterexample(s),m)));
 else{
  Symbol four=four_color_replacement_ordinal(s,4);
  geometry=E(AND(IN(R(four),U(card,A(orbit,m,a))),
   AND(IN(R(four),U(card,A(orbit,m,h6))),IN(R(four),U(card,A(orbit,m,h7))))));
 }
 const DefinitionExpr *suffix=P1(A(c5,V0,R(Y))),*guard=AND(live,AND(fit,AND(hat,R(geometry))));
 return E(IMP(guard,A(raw_fit,suffix,PAIR(m,x5))));
}
Symbol four_color_discharge_converse_c5_fit_body(DefinitionState *s){return discharge_converse_c5_fit(s,false);}
Symbol four_color_map_discharge_converse_c5_fit_body(DefinitionState *s){return discharge_converse_c5_fit(s,true);}

/* The c4 spoke and hat reach the original spoke faces after one F step.
 * The c5 hat reaches E(I^3(E(F(a)))) where I=E N is the face inverse. */
Symbol four_color_map_discharge_c4_rotations_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),node=require_map_node(s);
 const DefinitionExpr *m=R(X),*a=R(Y),*e=U(edge,m),*f=U(face,m),*n=U(node,m);
 const DefinitionExpr *e0=A(at,e,a),*e1=A(at,e,A(at,f,a)),*eff=A(at,e,A(at,f,A(at,f,a)));
 const DefinitionExpr *x4=A(at,f,eff),*x5=A(at,f,x4),*spoke4=A(at,e,x4);
 const DefinitionExpr *hat4=A(at,e,A(at,f,A(at,f,spoke4))),*hat5=A(at,e,A(at,f,A(at,f,A(at,e,x5))));
 const DefinitionExpr *back=A(at,e,A(at,n,e1)),*back2=A(at,e,A(at,n,back)),*back3=A(at,e,A(at,n,back2));
 const DefinitionExpr *inverse_forward=EQ(A(at,e,A(at,n,A(at,f,a))),a);
 const DefinitionExpr *forward_inverse=EQ(A(at,f,A(at,e,A(at,n,a))),a);
 const DefinitionExpr *outputs=AND(EQ(A(at,f,spoke4),e1),AND(EQ(A(at,f,hat4),e0),
  AND(EQ(A(at,f,hat5),A(at,e,back3)),AND(inverse_forward,forward_inverse))));
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(a,U(darts,m))));
 return E(IMP(guard,outputs));
}
Symbol four_color_map_discharge_face_step_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),face=require_map_face(s),
  at=require_graph_apply(s),orbit=require_map_face_orbit(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*next=A(at,U(face,m),x),*D=U(darts,m);
 const DefinitionExpr *guard=AND(U(valid,m),IN(x,D));
 const DefinitionExpr *result=AND(IN(next,D),EQ(A(orbit,m,next),A(orbit,m,x)));
 return E(IMP(guard,result));
}
Symbol four_color_map_discharge_face_back_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),face=require_map_face(s),
  at=require_graph_apply(s),inv=require_inverse(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*f=U(face,m),*D=U(darts,m),*before=A(at,U(inv,f),x);
 const DefinitionExpr *guard=AND(U(valid,m),IN(x,D));
 return E(IMP(guard,AND(IN(before,D),EQ(A(at,f,before),x))));
}
Symbol four_color_map_discharge_converse_outgoing_site_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),edge=require_map_edge(s),
  at=require_graph_apply(s),inv=require_inverse(s),anchor=require_map_discharge_converse_anchor(s);
 const DefinitionExpr *m=R(X),*x=R(Y),*back=U(inv,U(face,m)),*D=U(darts,m);
 const DefinitionExpr *mate=A(at,U(edge,m),x),*original=A(at,back,A(at,back,mate));
 const DefinitionExpr *target=A(at,back,A(at,back,x)),*actual=A(anchor,m,original);
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(x,D)));
 return E(IMP(guard,AND(IN(original,D),EQ(actual,target))));
}
Symbol four_color_map_discharge_converse_advance_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),
  at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),node=require_map_node(s),
  anchor=require_map_discharge_converse_anchor(s);
 const DefinitionExpr *m=R(X),*a=R(Y),*e=U(edge,m),*n=U(node,m),*f=U(face,m),*b=A(anchor,m,a);
 const DefinitionExpr *eff=A(at,e,A(at,f,A(at,f,a))),*i=A(at,e,A(at,n,eff)),*ii=A(at,e,A(at,n,i));
 const DefinitionExpr *forward=A(at,f,b),*next=A(at,f,forward);
 return E(IMP(AND(U(valid,m),IN(a,U(darts,m))),AND(EQ(b,ii),AND(EQ(forward,i),EQ(next,eff)))));
}
static Symbol discharge_c4_faces(DefinitionState *s,unsigned period){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *m=R(X),*a=R(Y),*f=U(face,m),*e=U(edge,m);
 const DefinitionExpr *e0=A(at,e,a),*e1=A(at,e,A(at,f,a)),*eff=A(at,e,A(at,f,A(at,f,a)));
 const DefinitionExpr *q=A(at,f,eff),*spoke=A(at,e,q),*hat=A(at,e,A(at,f,A(at,f,spoke)));
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(a,U(darts,m))));
 if(period){
  Symbol nth=four_color_replacement_ordinal(s,period),x=E(e1);
  for(unsigned i=3;i<period;++i)x=E(A(at,f,R(x)));
  const DefinitionExpr *mate=A(at,e,A(at,f,q)),*hat5=A(at,e,A(at,f,A(at,f,mate)));
  const DefinitionExpr *size=EQ(U(card,A(orbit,m,e1)),R(nth));
  return E(IMP(AND(guard,size),EQ(A(orbit,m,hat5),A(orbit,m,A(at,e,R(x))))));
 }
 Symbol rays[5],current=E(spoke),source=E(e1);
 rays[0]=E(EQ(A(orbit,m,spoke),A(orbit,m,e1)));
 rays[1]=E(EQ(A(orbit,m,hat),A(orbit,m,e0)));
 current=E(A(at,f,A(at,f,R(current))));
 source=E(A(at,f,R(source)));
 for(unsigned k=2;k<5;++k){
  current=E(A(at,f,R(current)));source=E(A(at,f,R(source)));
  rays[k]=E(EQ(A(orbit,m,A(at,e,R(current))),A(orbit,m,A(at,e,R(source)))));
 }
 Symbol result=rays[4];
 for(unsigned i=4;i-->0;)result=E(AND(R(rays[i]),R(result)));
 return E(IMP(guard,R(result)));
}
Symbol four_color_map_discharge_c4_faces_body(DefinitionState *s){return discharge_c4_faces(s,0);}
Symbol four_color_map_discharge_c4_wrap_5_body(DefinitionState *s){return discharge_c4_faces(s,5);}
Symbol four_color_map_discharge_c4_wrap_6_body(DefinitionState *s){return discharge_c4_faces(s,6);}
Symbol four_color_map_discharge_c4_wrap_7_body(DefinitionState *s){return discharge_c4_faces(s,7);}

static Symbol discharge_c12_faces(DefinitionState *s,unsigned period){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
  node=require_map_node(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *m=R(X),*a=R(Y),*f=U(face,m),*e=U(edge,m),*n=U(node,m);
 const DefinitionExpr *f2=A(at,f,A(at,f,a)),*f3=A(at,f,f2),*e3=A(at,e,f3);
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),IN(a,U(darts,m))));
 if(period){
  Symbol nth=four_color_replacement_ordinal(s,period),x=E(e3);
  for(unsigned i=2;i<period;++i)x=E(A(at,f,R(x)));
  const DefinitionExpr *e4=A(at,e,A(at,f,f3)),*hat4=A(at,e,A(at,f,A(at,f,e4)));
  const DefinitionExpr *size=EQ(U(card,A(orbit,m,e3)),R(nth));
  return E(IMP(AND(guard,size),EQ(A(orbit,m,hat4),A(orbit,m,A(at,e,R(x))))));
 }
 const DefinitionExpr *eff=A(at,e,f2),*once=A(at,e,A(at,n,eff)),*x1=A(at,e,A(at,n,once)),*x2=A(at,f,x1);
 const DefinitionExpr *s1=A(at,e,x1),*s2=A(at,e,x2),*h3=A(at,e,A(at,f,A(at,f,e3)));
 Symbol rows[5],a2=E(A(at,f,A(at,f,s2))),other=E(A(at,f,A(at,f,A(at,f,e3))));
 rows[0]=E(EQ(A(orbit,m,s1),A(orbit,m,h3)));
 rows[1]=E(EQ(A(orbit,m,s2),A(orbit,m,e3)));
 for(unsigned j=2;j<5;++j){
  rows[j]=E(EQ(A(orbit,m,A(at,e,R(a2))),A(orbit,m,A(at,e,R(other)))));
  if(j<4){a2=E(A(at,f,R(a2)));other=E(A(at,f,R(other)));}
 }
 Symbol result=rows[4];
 for(unsigned i=4;i-->0;)result=E(AND(R(rows[i]),R(result)));
 return E(IMP(guard,R(result)));
}
Symbol four_color_map_discharge_c12_faces_body(DefinitionState *s){return discharge_c12_faces(s,0);}
Symbol four_color_map_discharge_c12_wrap_5_body(DefinitionState *s){return discharge_c12_faces(s,5);}
Symbol four_color_map_discharge_c12_wrap_6_body(DefinitionState *s){return discharge_c12_faces(s,6);}
Symbol four_color_map_discharge_c12_wrap_7_body(DefinitionState *s){return discharge_c12_faces(s,7);}

/* X=(rule,(map,a)), Y is the candidate c5 suffix. The c4 hat is
 * established independently of the suffix fit. */
Symbol four_color_map_discharge_converse_c4_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
  exact=require_discharge_map_exact_fit(s),raw_fit=require_map_discharge_raw_fit(s),
  c4=four_color_discharge_require(s,DR_C4),h=four_color_discharge_require(s,DR_C4_H),
  has=four_color_parts_require(s,PT_CONTAINS),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *r=V0,*m=P0(V1),*a=P1(V1),*e=U(edge,m),*f=U(face,m),*eff=A(at,e,A(at,f,A(at,f,a)));
 const DefinitionExpr *x4=A(at,f,eff),*x5=A(at,f,x4);
 const DefinitionExpr *hat=A(at,e,A(at,f,A(at,f,A(at,e,x5))));
 const DefinitionExpr *fit_hat=A(has,U(h,r),U(card,A(orbit,m,hat)));
 const DefinitionExpr *next=A(raw_fit,R(Y),PAIR(m,x5)),*current=A(raw_fit,A(c4,r,R(Y)),PAIR(m,x4));
 const DefinitionExpr *live=IN(a,U(darts,m)),*checked=A(exact,r,V1);
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(live,checked)));
 return E(IMP(guard,AND(fit_hat,IMP(next,current))));
}
/* X=(rule,(map,a)), Y=(h23,suffix). The c3 head adds one sector. */
Symbol four_color_map_discharge_converse_c3_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
  exact=require_discharge_map_exact_fit(s),raw_fit=require_map_discharge_raw_fit(s),
  c3=four_color_discharge_require(s,DR_C3),has=four_color_parts_require(s,PT_CONTAINS),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *r=V0,*m=P0(V1),*a=P1(V1),*e=U(edge,m),*f=U(face,m),*eff=A(at,e,A(at,f,A(at,f,a)));
 const DefinitionExpr *x4=A(at,f,eff),*spoke=A(at,e,eff),*hat=A(at,e,A(at,f,A(at,f,spoke)));
 const DefinitionExpr *fit_hat=A(has,P0(R(Y)),U(card,A(orbit,m,hat)));
 const DefinitionExpr *next=A(raw_fit,P1(R(Y)),PAIR(m,x4)),*current=A(raw_fit,A(c3,r,R(Y)),PAIR(m,eff));
 const DefinitionExpr *geometry=AND(U(valid,m),AND(U(minimal,m),IN(a,U(darts,m))));
 return E(IMP(AND(geometry,AND(A(exact,r,V1),AND(fit_hat,next))),current));
}
/* X=(rule,(map,a)), Y is a c3 suffix at E(F^2(a)). The c12 head
 * starts at the actual inverse-face anchor of the target table. */
Symbol four_color_map_discharge_converse_c12_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),at=require_graph_apply(s),face=require_map_face(s),edge=require_map_edge(s),
  exact=require_discharge_map_exact_fit(s),raw_fit=require_map_discharge_raw_fit(s),
  anchor=require_map_discharge_converse_anchor(s),c12=four_color_discharge_require(s,DR_C12),
  input_hat=four_color_discharge_require(s,DR_C12_H),has=four_color_parts_require(s,PT_CONTAINS),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *r=V0,*m=P0(V1),*a=P1(V1),*e=U(edge,m),*f=U(face,m),*eff=A(at,e,A(at,f,A(at,f,a)));
 const DefinitionExpr *spoke=A(at,e,eff),*hat=A(at,e,A(at,f,A(at,f,spoke))),*b=A(anchor,m,a);
 const DefinitionExpr *good_hat=A(has,U(input_hat,r),U(card,A(orbit,m,hat)));
 const DefinitionExpr *next=A(raw_fit,R(Y),PAIR(m,eff)),*current=A(raw_fit,A(c12,r,R(Y)),PAIR(m,b));
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(IN(a,U(darts,m)),A(exact,r,V1))));
 return E(IMP(guard,AND(good_hat,IMP(next,current))));
}
Symbol four_color_map_discharge_converse_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),exact=require_discharge_map_exact_fit(s),raw_fit=require_map_discharge_raw_fit(s),
  anchor=require_map_discharge_converse_anchor(s),conv=four_color_discharge_require(s,DR_CONVERSE),
  has=four_color_parts_require(s,PT_CONTAINS),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *m=P0(R(Y)),*a=P1(R(Y)),*b=A(anchor,m,a),*raw=U(conv,R(X));
 const DefinitionExpr *guard=AND(U(valid,m),AND(U(minimal,m),AND(IN(a,U(darts,m)),A(exact,R(X),R(Y)))));
 const DefinitionExpr *range=A(has,P0(raw),U(card,A(orbit,m,b))),*part=A(raw_fit,P1(raw),PAIR(m,b));
 return E(IMP(guard,AND(range,part)));
}

/* Each converse test uses the same original rule index, even when
 * distinct indices contain equal source rules or yield equal converses. */
static Symbol converse_row(DefinitionState *s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),
  conv=four_color_discharge_require(s,DR_CONVERSE),fit=require_map_discharge_raw_fit(s),
  has=four_color_parts_require(s,PT_CONTAINS),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *position=P1(R(Y)),*rule=U(conv,A(at,P0(R(Y)),R(X)));
 const DefinitionExpr *size=U(card,A(orbit,P0(position),P1(position)));
 return E(AND(A(has,P0(rule),size),A(fit,P1(rule),position)));
}
GET(require_map_discharge_converse_row,"mapDischargeConverseRow",2,converse_row)
static Symbol incoming_upper(DefinitionState *s){
 Operations o=operations(s);Symbol sym=four_color_discharge_require(s,DR_SYM),
  base=require_discharge_base_rules(s),row=require_map_discharge_converse_row(s),
  len=require_list_length(s),face=require_map_face(s),inv=require_inverse(s),
  apply=require_graph_apply(s),card=require_cardinality(s),select=require_select(s);
 const DefinitionExpr *back=U(inv,U(face,R(X))),*anchor=A(apply,back,A(apply,back,R(Y)));
 const DefinitionExpr *rules=U(sym,R(base)),*data=PAIR(rules,PAIR(R(X),anchor));
 return E(U(card,SELECT(U(len,rules),A(row,B,L(data)))));
}
GET(require_map_discharge_incoming_upper,"mapDischargeIncomingUpper",2,incoming_upper)
Symbol four_color_map_discharge_incoming_bound_body(DefinitionState *s){
 Operations o=operations(s);Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),out=require_map_discharge_outgoing(s),upper=require_map_discharge_incoming_upper(s),
  edge=require_map_edge(s),apply=require_graph_apply(s);
 const DefinitionExpr *guard=AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X)))));
 const DefinitionExpr *mate=A(apply,U(edge,R(X)),R(Y));
 return E(IMP(guard,A(o.subset,A(out,R(X),mate),A(upper,R(X),R(Y)))));
}

/* A row is indexed in the original rule list. Filtering contributes its
 * one aligned part only when the actual source or converse guard holds. */
static Symbol aligned_filter_row(DefinitionState *s,bool target){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),nat=require_to_nat(s),
  conv=four_color_discharge_require(s,DR_CONVERSE),has=four_color_parts_require(s,PT_CONTAINS),
  fit=four_color_parts_require(s,PT_FIT),box=four_color_discharge_require(s,DR_BOX),
  align=four_color_local_bound_require(s,LB_ALIGN);
 const DefinitionExpr *native=A(at,P0(R(Y)),R(X)),*c=U(conv,native),*hub=P0(P1(R(Y))),*rest=P1(P1(R(Y)));
 const DefinitionExpr *part=target?P1(c):native,*test=target?A(has,P0(c),hub):EQ(U(len,native),U(nat,hub));
 return E(AND(test,A(fit,A(align,U(box,part),PAIR(hub,P0(rest))),P1(rest))));
}
static Symbol source_fit_row(DefinitionState *s){return aligned_filter_row(s,false);}
static Symbol target_fit_row(DefinitionState *s){return aligned_filter_row(s,true);}
GET(require_discharge_source_fit_row,"dischargeSourceFitRow",2,source_fit_row)
GET(require_discharge_target_fit_row,"dischargeTargetFitRow",2,target_fit_row)
static Symbol aligned_filter_count_body(DefinitionState *s,bool target){
 Operations o=operations(s);Symbol scan=four_color_discharge_require(s,target?DR_TARGET_ALL:DR_SOURCE_ALL),
  table=four_color_local_bound_require(s,LB_TABLE),count=require_local_pattern_count(s),nat=require_natural(s),
  row=target?require_discharge_target_fit_row(s):require_discharge_source_fit_row(s),
  card=require_cardinality(s),select=require_select(s);
 const DefinitionExpr *hub=P0(P1(R(Y))),*data=PAIR(P0(R(Y)),hub),*rest=P1(P1(R(Y))),*env=PAIR(hub,P0(rest));
 const DefinitionExpr *rules=A(scan,R(X),data),*seen=A(count,A(table,rules,env),P1(rest));
 return E(IMP(U(nat,R(X)),EQ(seen,U(card,SELECT(R(X),A(row,B,L(R(Y))))))));
}
Symbol four_color_discharge_source_table_count_body(DefinitionState *s){return aligned_filter_count_body(s,false);}
Symbol four_color_discharge_target_table_count_body(DefinitionState *s){return aligned_filter_count_body(s,true);}

/* Saturated structure subtraction exposes its natural remainder when the
 * subtrahend lies at or below the endpoint. */
Symbol four_color_structure_subtract_remainder_body(DefinitionState *s){
 Operations o=operations(s);Symbol nat=require_natural(s),sub=four_color_structure_require(s,SC_SUB),add=require_integer_add(s);
 const DefinitionExpr *rest=A(sub,R(X),R(Y)),*sizes=AND(U(nat,R(X)),U(nat,R(Y)));
 return E(IMP(AND(sizes,NOT(IN(R(X),R(Y)))),AND(U(nat,rest),EQ(R(X),A(add,R(Y),rest)))));
}

Symbol four_color_discharge_rotation_indices_body(DefinitionState *s){
 Operations o=operations(s);Symbol nat=require_natural(s),add=require_integer_add(s),rot=four_color_parts_require(s,PT_ROT_INDEX);
 const DefinitionExpr *width=A(add,V0,V1),*env=PAIR(width,V1);
 const DefinitionExpr *left=IMP(IN(R(Y),V0),EQ(A(rot,R(Y),env),A(add,V1,R(Y))));
 const DefinitionExpr *right=IMP(IN(R(Y),V1),EQ(A(rot,A(add,V0,R(Y)),env),R(Y)));
 return E(IMP(AND(U(nat,V0),U(nat,V1)),AND(left,right)));
}

/* The offset used by LB_ALIGN before expanding one sector into five cells. */
static Symbol discharge_alignment_shift(DefinitionState *s){
 Operations o=operations(s);Symbol nat=require_to_nat(s),add=four_color_structure_require(s,SC_ADD),
  sub=four_color_structure_require(s,SC_SUB),lt=four_color_structure_require(s,SC_LT),next=require_natural_successor(s);
 Symbol one=definition_unary(s,next,o.zero),two=definition_unary(s,next,one);
 const DefinitionExpr *size=U(nat,R(X)),*site=U(nat,R(Y));
 const DefinitionExpr *within=ITE(A(lt,site,R(two)),A(add,size,site),site);
 return E(A(sub,within,R(two)));
}
GET(require_discharge_alignment_shift,"dischargeAlignmentShift",2,discharge_alignment_shift)

Symbol four_color_discharge_alignment_shift_body(DefinitionState *s){
 Operations o=operations(s);Symbol next=require_natural_successor(s),nat=require_natural(s),
  shift=require_discharge_alignment_shift(s),add=require_integer_add(s);
 Symbol one=definition_unary(s,next,o.zero),two=definition_unary(s,next,one);
 const DefinitionExpr *k=A(shift,R(X),R(Y)),*test=IN(R(Y),R(two)),*restore=A(add,R(two),k);
 const DefinitionExpr *size=AND(U(nat,R(X)),AND(IN(R(two),R(X)),IN(R(Y),R(X))));
 const DefinitionExpr *low=IMP(test,AND(IN(k,R(X)),EQ(restore,A(add,R(X),R(Y)))));
 const DefinitionExpr *high=IMP(NOT(test),AND(IN(k,R(X)),EQ(restore,R(Y))));
 return E(IMP(size,AND(low,high)));
}

/* X=(map,anchor), Y indexes a site on the actual face cycle. */
Symbol four_color_map_discharge_aligned_anchor_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  shift=require_discharge_alignment_shift(s),prefix=require_map_degree_prefix(s),cycle=require_map_face_cycle(s),
  list=require_to_list(s),at=require_graph_apply(s),face=require_map_face(s),inv=require_inverse(s),next=require_natural_successor(s);
 Symbol one=definition_unary(s,next,o.zero),two=definition_unary(s,next,one);
 const DefinitionExpr *m=V0,*a=V1,*D=U(darts,m),*n=U(card,A(orbit,m,a)),*k=A(shift,n,R(Y));
 const DefinitionExpr *site=A(at,U(list,A(cycle,m,a)),R(Y)),*back=U(inv,U(face,m)),*position=A(at,back,A(at,back,site));
 const DefinitionExpr *pivot=P0(A(prefix,k,PAIR(m,a)));
 const DefinitionExpr *guard=AND(IN(a,D),AND(IN(R(two),n),IN(R(Y),n)));
 return E(IMP(guard,AND(IN(k,n),AND(IN(site,D),EQ(pivot,position)))));
}

/* Y=((map,anchor),site). Relate the actual aligned box to the actual
 * observations at the double face predecessor of that site. */
Symbol four_color_map_discharge_aligned_fit_body(DefinitionState *s){
 Operations o=operations(s);Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  cycle=require_map_face_cycle(s),list=require_to_list(s),at=require_graph_apply(s),face=require_map_face(s),
  inv=require_inverse(s),next=require_natural_successor(s),fit=four_color_parts_require(s,PT_FIT),
  obs=require_map_degree_observations(s),aligned=four_color_local_bound_require(s,LB_ALIGN),
  padded=require_part_observation_fit(s);
 Symbol one=definition_unary(s,next,o.zero),two=definition_unary(s,next,one);
 const DefinitionExpr *ambient=P0(R(Y)),*m=P0(ambient),*a=P1(ambient),*site=P1(R(Y)),*n=U(card,A(orbit,m,a));
 const DefinitionExpr *z=A(at,U(list,A(cycle,m,a)),site),*back=U(inv,U(face,m)),*anchor=A(at,back,A(at,back,z));
 const DefinitionExpr *before=A(obs,m,PAIR(a,n)),*after=A(obs,m,PAIR(anchor,n));
 const DefinitionExpr *guard=AND(IN(a,U(darts,m)),AND(IN(R(two),n),IN(site,n)));
 return E(IMP(guard,EQ(A(fit,A(aligned,R(X),PAIR(n,site)),before),A(padded,R(X),after))));
}

/* The raw converse part may cover a shorter observation word. Its
 * omitted coordinates impose no conditions on the complete face. */
Symbol four_color_map_discharge_raw_fit_full_body(DefinitionState *s){
 Operations o=operations(s);Symbol raw=require_map_discharge_raw_fit(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  box=four_color_discharge_require(s,DR_BOX),obs=require_map_degree_observations(s),
  padded=require_part_observation_fit(s),len=require_list_length(s);
 const DefinitionExpr *n=U(card,A(orbit,P0(R(Y)),P1(R(Y)))),*w=A(obs,P0(R(Y)),PAIR(P1(R(Y)),n));
 const DefinitionExpr *fit=A(raw,R(X),R(Y)),*all=A(padded,U(box,R(X)),w);
 return E(AND(IMP(fit,all),IMP(EQ(U(len,R(X)),n),IMP(all,fit))));
}

/* X=(map,anchor), Y=site index. This is the one-site target table used
 * by LB_TARGETS before the site tables are concatenated. */
static Symbol discharge_map_table_body(DefinitionState *s,bool incoming,bool catalog_check){
 Operations o=operations(s);Symbol sym=four_color_discharge_require(s,DR_SYM),base=require_discharge_base_rules(s),
  select=four_color_discharge_require(s,incoming?DR_TARGET:DR_SOURCE),table=four_color_local_bound_require(s,LB_TABLE),
  count=require_local_pattern_count(s),out=require_map_discharge_outgoing(s),edge=require_map_edge(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),
  orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),obs=require_map_degree_observations(s),
  cycle=require_map_face_cycle(s),list=require_to_list(s),at=require_graph_apply(s),next=require_natural_successor(s);
 Symbol one=definition_unary(s,next,o.zero),two=definition_unary(s,next,one);
 const DefinitionExpr *m=V0,*a=V1,*n=U(card,A(orbit,m,a)),*z=A(at,U(list,A(cycle,m,a)),R(Y));
 const DefinitionExpr *rules=U(sym,R(base)),*word=A(table,A(select,rules,n),PAIR(n,R(Y)));
 const DefinitionExpr *observations=A(obs,m,PAIR(a,n)),*actual=A(out,m,incoming?A(at,U(edge,m),z):z);
 const DefinitionExpr *size=AND(IN(a,U(darts,m)),AND(IN(R(two),n),IN(R(Y),n)));
 Symbol valid_rules=four_color_discharge_require(s,DR_RULE_VALID_ALL),length=require_list_length(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *basis=incoming?U(minimal,m):U(round,A(valid_rules,U(length,rules),rules));
 const DefinitionExpr *guard=AND(incoming||catalog_check?AND(U(valid,m),basis):U(valid,m),size),*value=A(count,word,observations);
 return E(IMP(guard,incoming?SUBSET(actual,value):EQ(actual,value)));
}
Symbol four_color_map_discharge_target_table_bound_body(DefinitionState *s){return discharge_map_table_body(s,true,false);}
Symbol four_color_map_discharge_source_table_exact_body(DefinitionState *s){return discharge_map_table_body(s,false,true);}

static Symbol discharge_list_validation_body(DefinitionState *s,bool catalog){
 Operations o=operations(s);
 Symbol valid=four_color_discharge_require(s,DR_VALID),sector=four_color_discharge_require(s,DR_SECTOR_VALID),
  rules=four_color_discharge_require(s,DR_RULE_VALID_ALL),len=require_list_length(s),fold=require_list_and_fold(s);
 const DefinitionExpr *native=catalog?A(rules,U(len,R(X)),R(X)):U(valid,R(X));
 return E(EQ(native,A(fold,R(X),U(catalog?valid:sector,B))));
}
Symbol four_color_discharge_part_validation_body(DefinitionState *s){return discharge_list_validation_body(s,false);}
Symbol four_color_discharge_rule_validation_body(DefinitionState *s){return discharge_list_validation_body(s,true);}

Symbol four_color_discharge_catalog_validity_body(DefinitionState *s){
 Symbol sym=four_color_discharge_require(s,DR_SYM),base=require_discharge_base_rules(s),
  valid=four_color_discharge_require(s,DR_RULE_VALID_ALL),len=require_list_length(s),round=definition_symbol(s,"ite.RoundBool");
 const DefinitionExpr *rules=U(sym,R(base));
 return E(U(round,A(valid,U(len,rules),rules)));
}

Symbol four_color_discharge_base_validity_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol base=require_discharge_base_rules(s),len=require_list_length(s),valid=four_color_discharge_require(s,DR_VALID),
  at=four_color_structure_require(s,SC_AT);
 return E(AI(IN(B,L(U(len,R(base)))),U(valid,A(at,L(R(base)),B))));
}

Symbol four_color_map_discharge_source_table_body(DefinitionState *s){return discharge_map_table_body(s,false,false);}

Symbol four_color_map_discharge_score_position_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  face=require_map_face_cycle(s),list=require_to_list(s),at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT),
  scores=require_map_discharge_scores(s),score=require_map_discharge_score(s),len=require_list_length(s);
 const DefinitionExpr *m=V0,*a=V1,*n=U(card,A(orbit,m,a)),*j=R(Y),*word=A(scores,m,PAIR(a,n));
 const DefinitionExpr *site=A(at,U(list,A(face,m,a)),j);
 return E(IMP(AND(IN(a,U(darts,m)),IN(j,n)),AND(EQ(U(len,word),n),EQ(A(read,word,j),A(score,m,site)))));
}

/* X=(incoming,(outgoing,upper)), Y=(positive,negative). */
Symbol four_color_discharge_score_count_bound_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol nat=require_natural(s),normal=require_to_nat(s),add=four_color_structure_require(s,SC_ADD),
  lt=four_color_structure_require(s,SC_LT),sub=require_integer_sub(s),le=require_integer_le(s);
 const DefinitionExpr *incoming=V0,*out=P0(V1),*upper=P1(V1);
 const DefinitionExpr *pos=U(normal,P0(R(Y))),*neg=U(normal,P1(R(Y)));
 const DefinitionExpr *types=AND(U(nat,incoming),AND(U(nat,out),U(nat,upper)));
 const DefinitionExpr *comparison=NOT(A(lt,A(add,out,pos),A(add,upper,neg)));
 const DefinitionExpr *guard=AND(types,AND(SUBSET(incoming,upper),comparison));
 return E(IMP(guard,A(le,A(sub,incoming,out),A(sub,pos,neg))));
}

static Symbol discharge_normalized_body(DefinitionState *s,bool align,bool incoming){
 Operations o=operations(s);Symbol n=require_to_nat(s);
 if(align){
  Symbol op=four_color_local_bound_require(s,LB_ALIGN);
  return E(EQ(R(op),A(op,R(X),PAIR(U(n,P0(R(Y))),U(n,P1(R(Y)))))));
 }
 Symbol op=four_color_discharge_require(s,incoming?DR_TARGET:DR_SOURCE);
 return E(EQ(R(op),A(op,R(X),U(n,R(Y)))));
}
Symbol four_color_discharge_source_normalized_body(DefinitionState *s){return discharge_normalized_body(s,false,false);}
Symbol four_color_discharge_target_normalized_body(DefinitionState *s){return discharge_normalized_body(s,false,true);}
Symbol four_color_discharge_align_normalized_body(DefinitionState *s){return discharge_normalized_body(s,true,false);}

/* X is a native local-bound record and Y=(map,anchor). */
Symbol four_color_map_discharge_local_score_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),len=require_list_length(s),
  at=four_color_structure_require(s,SC_AT),normal=require_to_nat(s),integer=require_to_int(s),
  fit=four_color_parts_require(s,PT_FIT),decode=four_color_discharge_require(s,DR_BOX),
  instance=four_color_local_bound_require(s,LB_INSTANCE),obs=require_map_degree_observations(s),
  scores=require_map_discharge_scores(s),le=require_integer_le(s),add=require_integer_add(s),sub=require_integer_sub(s),
  suc=require_natural_successor(s);
 Symbol one=definition_unary(s,suc,o.zero),two=definition_unary(s,suc,one);
 const DefinitionExpr *m=P0(R(Y)),*a=P1(R(Y)),*n=U(card,A(orbit,m,a)),*sites=R(four_color_local_bound_site_list(s,X));
 const DefinitionExpr *hub=U(normal,V0),*word=A(scores,m,PAIR(a,n)),*degrees=A(obs,m,PAIR(a,n));
 const DefinitionExpr *i=U(normal,A(at,sites,ZERO)),*j=U(normal,A(at,sites,R(one)));
 const DefinitionExpr *both_sites=EQ(U(len,sites),R(two));
 const DefinitionExpr *geometry=AND(U(valid,m),AND(U(minimal,m),AND(IN(a,U(darts,m)),EQ(hub,n))));
 const DefinitionExpr *lengths=OR(EQ(U(len,sites),R(one)),both_sites);
 const DefinitionExpr *range=AND(lengths,AND(IN(i,n),IMP(both_sites,IN(j,n))));
 const DefinitionExpr *fitted=A(fit,U(decode,P0(V1)),degrees),*known=A(instance,R(X),degrees);
 const DefinitionExpr *positive=U(normal,P0(P1(P1(P1(R(X)))))),*negative=U(normal,P0(P1(P1(P1(P1(R(X)))))));
 const DefinitionExpr *s1=U(integer,A(at,word,i)),*s2=U(integer,A(at,word,j));
 const DefinitionExpr *guard=AND(geometry,AND(range,AND(fitted,known)));
 return E(IMP(guard,A(le,ITE(both_sites,A(add,s1,s2),s1),A(sub,positive,negative))));
}

Symbol four_color_discharge_sector_box_same_body(DefinitionState *s){
 Operations o=operations(s);Symbol same=four_color_discharge_require(s,DR_SECTOR_SAME),round=definition_symbol(s,"ite.RoundBool"),
  decode=require_discharge_box_sector(s),at=four_color_structure_require(s,SC_AT),range=four_color_parts_require(s,PT_SAME),
  next=require_natural_successor(s),five=o.zero;
 for(unsigned i=0;i<5;++i)five=definition_unary(s,next,five);
 const DefinitionExpr *guard=AND(U(round,A(same,V0,V1)),IN(R(Y),R(five)));
 return E(IMP(guard,A(range,A(at,U(decode,V0),R(Y)),A(at,U(decode,V1),R(Y)))));
}
Symbol four_color_discharge_part_box_same_body(DefinitionState *s){
 Operations o=operations(s);Symbol same=four_color_discharge_require(s,DR_SAME),round=definition_symbol(s,"ite.RoundBool"),
  decode=four_color_discharge_require(s,DR_BOX),box=four_color_local_bound_require(s,LB_BOX_EQ);
 return E(IMP(U(round,A(same,V0,V1)),A(box,U(decode,V0),U(decode,V1))));
}
