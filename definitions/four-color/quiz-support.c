#include "internal.h"
#include "contracts.h"
#include "part-map.h"
#include "quiz-match.h"
#include "quiz-geometry.h"
#include "quiz-support.h"
#include "embedding.h"

Symbol four_color_quiz_checked_match_rows_body(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_quiz_match_require(s,QM_CHECK),
   row=four_color_quiz_match_require(s,QM_ROW),length=require_list_length(s);
 const DefinitionExpr *quiz=P0(R(X)),*rows=P0(P1(quiz));
 return E(IMP(U(check,R(X)),AI(IN(B,L(U(length,rows))),A(row,B,L(R(X))))));
}

Symbol four_color_quiz_checked_source_local_body(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_quiz_require(s,QZ_CHECK),local=four_color_quiz_require(s,QZ_LOCAL);
 return E(IMP(U(check,R(X)),U(local,R(X))));
}

Symbol four_color_quiz_checked_source_rows_body(DefinitionState *s){
 Operations o=operations(s);Symbol local=four_color_quiz_require(s,QZ_LOCAL),
   node=four_color_quiz_require(s,QZ_NODE_ROW),cover=four_color_quiz_require(s,QZ_COVER_ROW),length=require_list_length(s);
 const DefinitionExpr *rows=P0(P1(R(X))),*data=P0(R(X)),*edges=P0(data);
 return E(IMP(U(local,R(X)),AND(AI(IN(B,L(U(length,rows))),A(node,B,L(R(X)))),
   AI(IN(B,L(U(length,edges))),A(cover,B,L(R(X)))))));
}

Symbol four_color_quiz_checked_same_location_body(DefinitionState *s){
 Operations o=operations(s);Symbol same=four_color_quiz_match_require(s,QM_SAME),location=require_map_quiz_location(s);
 return E(IMP(A(same,P0(R(Y)),P1(R(Y))),
   EQ(A(location,V0,PAIR(V1,P0(R(Y)))),A(location,V0,PAIR(V1,P1(R(Y)))))));
}

static Symbol tag_number(DefinitionState *s,unsigned tag){
 Symbol x=definition_symbol(s,"bool.False"),next=require_natural_successor(s);
 while(tag--)x=definition_unary(s,next,x);
 return x;
}
static Symbol match_test_location(DefinitionState *s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),
   left=four_color_quiz_match_require(s,QM_STEP_L),right=four_color_quiz_match_require(s,QM_STEP_R);
 const DefinitionExpr *data=R(X),*rows=P0(P1(P0(data))),*locs=P0(P1(P1(P1(data)))),
   *row=A(at,rows,R(Y)),*tag=P0(row),*x=A(at,locs,R(Y));
 return E(ITE(EQ(tag,R(tag_number(s,5))),A(left,x,data),
   ITE(EQ(tag,R(tag_number(s,6))),A(right,x,data),x)));
}
GET(require_quiz_match_test_location,"quizMatchTestLocation",2,match_test_location)

static Symbol map_quiz_visit_target(DefinitionState *s){
 Operations o=operations(s);Symbol test=require_quiz_match_test_location(s),location=require_map_quiz_location(s),
   node=require_map_node(s),edge=require_map_edge(s),at=require_graph_apply(s),read=four_color_structure_require(s,SC_AT);
 const DefinitionExpr *data=P0(R(Y)),*index=P1(R(Y)),*map=P0(R(X)),*anchor=P1(R(X));
 const DefinitionExpr *rows=P0(P1(P0(data))),*tag=P0(A(read,rows,index));
 const DefinitionExpr *visit=A(location,map,PAIR(anchor,A(test,data,index)));
 /* The source visits E(N(L(x))) for tag 5, one face step before the
  * location at which its degree is tested. */
 return E(ITE(EQ(tag,R(tag_number(s,5))),A(at,U(edge,map),A(at,U(node,map),visit)),visit));
}
GET(require_map_quiz_visit_target,"mapQuizVisitTarget",2,map_quiz_visit_target)

static Symbol quiz_checked_map_visit(DefinitionState *s,unsigned kind){
 Operations o=operations(s);Symbol exact=require_part_map_exact_fit(s),darts=require_map_darts(s),
   valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),check=four_color_quiz_match_require(s,QM_CHECK),
   read=four_color_structure_require(s,SC_AT),len=require_list_length(s),visit=require_map_quiz_visit_target(s),
   orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *data=P0(R(Y)),*i=P1(R(Y)),*map=P0(R(X)),*anchor=P1(R(X)),*hub=P0(P1(data)),*box=P0(P1(P1(data)));
 const DefinitionExpr *rows=P0(P1(P0(data))),*row=A(read,rows,i),*tag=P0(row),*degree=P0(P1(row));
 const DefinitionExpr *eligible=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 const DefinitionExpr *fitted=A(exact,box,PAIR(map,PAIR(anchor,hub)));
 const DefinitionExpr *active=AND(IN(i,U(len,rows)),NOT(EQ(tag,ZERO)));
 const DefinitionExpr *premise=AND(eligible,AND(fitted,AND(U(check,data),active)));
 if(kind==1){
  Symbol lt=four_color_structure_require(s,SC_LT),range=four_color_quiz_match_require(s,QM_RANGE),
    test=require_quiz_match_test_location(s);
  const DefinitionExpr *locs=P0(P1(P1(P1(data)))),*where=A(read,locs,i);
  const DefinitionExpr *typed=AND(IN(P0(where),R(tag_number(s,20))),IN(P1(where),hub));
  const DefinitionExpr *nonzero=NOT(EQ(P0(where),ZERO)),*positive=A(lt,ZERO,A(range,A(test,data,i),data));
  return E(IMP(premise,AND(typed,AND(nonzero,positive))));
 }
 const DefinitionExpr *image=A(visit,R(X),R(Y));
 if(kind==2){
  Symbol location=require_map_quiz_location(s),motion=require_map_quiz_source_visit(s);
  const DefinitionExpr *locs=P0(P1(P1(P1(data)))),*start=A(location,map,PAIR(anchor,A(read,locs,i)));
  return E(IMP(premise,AND(IN(start,U(darts,map)),EQ(A(visit,R(X),PAIR(data,i)),A(motion,map,PAIR(tag,start))))));
 }
 return E(IMP(premise,
   AND(IN(image,U(darts,map)),EQ(U(card,A(orbit,map,image)),degree))));
}
Symbol four_color_quiz_checked_map_visit_body(DefinitionState *s){return quiz_checked_map_visit(s,0);}
Symbol four_color_quiz_checked_map_start_body(DefinitionState *s){return quiz_checked_map_visit(s,1);}
Symbol four_color_quiz_checked_map_visit_motion_body(DefinitionState *s){return quiz_checked_map_visit(s,2);}

static Symbol source_field(DefinitionState *s,unsigned index){
 Operations o=operations(s);Symbol field=X;
 while(index--)field=E(P1(R(field)));
 return E(P0(R(field)));
}
static Symbol source_face_head(DefinitionState *s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),faces=source_field(s,SC_FACE_ORBITS);
 return E(A(at,A(at,R(faces),R(Y)),ZERO));
}
GET(require_quiz_source_face_head,"quizSourceFaceHead",2,source_face_head)

Symbol four_color_structure_quiz_face_view_body(DefinitionState *s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),len=require_list_length(s),
   check=four_color_structure_require(s,SC_CHECK),map=four_color_structure_require(s,SC_MAP),
   head=require_quiz_source_face_head(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
   kernel=require_map_ring_kernel(s),inter=four_color_structure_require(s,SC_INTER);
 Symbol faces=source_field(s,SC_FACE_ORBITS),ring=source_field(s,SC_RING),edges=source_field(s,SC_EDGE);
 const DefinitionExpr *m=L(U(map,R(X))),*d=U(len,R(edges)),*r=L(R(ring)),*word=A(at,L(R(faces)),B);
 const DefinitionExpr *h=A(head,L(R(X)),B),*face=A(orbit,m,B),*size=U(card,face);
 const DefinitionExpr *stable=AI(IN(B,L(face)),EQ(A(head,L(L(R(X))),B),L(h)));
 const DefinitionExpr *disjoint=EQ(A(inter,U(len,word),PAIR(word,r)),ZERO);
 const DefinitionExpr *inside=IN(B,A(kernel,m,r));
 const DefinitionExpr *properties=AND(IN(h,face),AND(stable,AND(EQ(U(len,word),size),EQ(inside,disjoint))));
 return E(IMP(U(check,R(X)),AI(IN(B,L(d)),properties)));
}

Symbol four_color_structure_quiz_rotations_body(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_structure_require(s,SC_CHECK),
   map=four_color_structure_require(s,SC_MAP),at=four_color_structure_require(s,SC_AT),len=require_list_length(s),
   left=four_color_quiz_require(s,QZ_LEFT),right=four_color_quiz_require(s,QZ_RIGHT),apply=require_graph_apply(s),
   edge=require_map_edge(s),node=require_map_node(s);
 Symbol edges=source_field(s,SC_EDGE),nodes=source_field(s,SC_NODE);
 const DefinitionExpr *m=L(U(map,R(X))),*e=U(edge,m),*n=U(node,m),*ex=A(apply,e,B),*nx=A(apply,n,B);
 const DefinitionExpr *l=A(apply,n,A(apply,e,nx)),*r=A(apply,n,ex);
 const DefinitionExpr *width=L(U(len,R(edges))),*edge_read=A(at,L(R(edges)),B),*node_read=A(at,L(R(nodes)),B),
   *l_read=A(left,B,L(R(X))),*r_read=A(right,B,L(R(X)));
 const DefinitionExpr *values=AND(AND(IN(edge_read,width),EQ(edge_read,ex)),AND(AND(IN(node_read,width),EQ(node_read,nx)),
   AND(AND(IN(l_read,width),EQ(l_read,l)),AND(IN(r_read,width),EQ(r_read,r)))));
 return E(IMP(U(check,R(X)),AI(IN(B,L(U(len,R(edges)))),values)));
}

static Symbol quiz_count_cardinality(DefinitionState *s,unsigned count,unsigned row){
 Operations o=operations(s);Symbol nat=require_natural(s),card=require_cardinality(s),select=require_select(s),
   fold=four_color_quiz_require(s,count),test=four_color_quiz_require(s,row);
 return E(IMP(U(nat,R(X)),EQ(A(fold,R(X),R(Y)),U(card,A(select,R(X),A(test,B,L(R(Y))))))));
}
Symbol four_color_structure_quiz_face_count_body(DefinitionState *s){return quiz_count_cardinality(s,QZ_FACE_COUNT,QZ_FACE_ROW);}
Symbol four_color_structure_quiz_parent_count_body(DefinitionState *s){return quiz_count_cardinality(s,QZ_PARENT_COUNT,QZ_PARENT_ROW);}

static Symbol source_face_rows(DefinitionState *s){
 Operations o=operations(s);Symbol select=require_select(s),len=require_list_length(s),row=four_color_quiz_require(s,QZ_FACE_ROW);
 const DefinitionExpr *rows=P0(P1(R(X)));
 return E(SELECT(U(len,rows),A(row,B,PAIR(L(R(Y)),L(R(X))))));
}
GET(require_quiz_source_face_rows,"quizSourceFaceRows",2,source_face_rows)

static Symbol source_face_index(DefinitionState *s){
 Operations o=operations(s);Symbol rows=require_quiz_source_face_rows(s);
 const DefinitionExpr *selected=A(rows,R(X),R(Y));
 return E(CHOOSE(IN(B,L(selected))));
}
GET(require_quiz_source_face_index,"quizSourceFaceRowIndex",2,source_face_index)

static Symbol checked_face_cardinality(DefinitionState *s,bool choose){
 Operations o=operations(s);Symbol check=four_color_quiz_require(s,QZ_CHECK),map=four_color_structure_require(s,SC_MAP),
   darts=require_map_darts(s),kernel=require_map_ring_kernel(s),head=require_quiz_source_face_head(s),
   rows=require_quiz_source_face_rows(s),index=require_quiz_source_face_index(s),card=require_cardinality(s);
 const DefinitionExpr *data=P0(R(X)),*m=U(map,data),*source=A(head,data,R(Y)),*selected=A(rows,R(X),source);
 Symbol tail=E(data);
 for(unsigned j=0;j<SC_RING;++j)tail=E(P1(R(tail)));
 const DefinitionExpr *ring=P0(R(tail)),*inside=IN(R(Y),A(kernel,m,ring)),*checked=U(check,R(X));
 if(!choose)return E(IMP(AND(checked,IN(R(Y),U(darts,m))),EQ(U(card,selected),ITE(inside,ONE,ZERO))));
 const DefinitionExpr *i=A(index,R(X),source);
 return E(IMP(AND(checked,inside),AND(IN(i,selected),AI(IN(B,L(selected)),EQ(B,L(i))))));
}
Symbol four_color_quiz_checked_face_cardinality_body(DefinitionState *s){return checked_face_cardinality(s,false);}
Symbol four_color_quiz_checked_face_index_body(DefinitionState *s){return checked_face_cardinality(s,true);}

static Symbol map_quiz_source_visit(DefinitionState *s){
 Operations o=operations(s);Symbol at=require_graph_apply(s),edge=require_map_edge(s),node=require_map_node(s);
 const DefinitionExpr *m=R(X),*tag=P0(R(Y)),*start=P1(R(Y)),*e=U(edge,m),*n=U(node,m);
 const DefinitionExpr *l=A(at,n,A(at,e,A(at,n,start))),*r=A(at,n,A(at,e,start));
 return E(ITE(EQ(tag,R(tag_number(s,5))),A(at,e,A(at,n,l)),ITE(EQ(tag,R(tag_number(s,6))),r,start)));
}
GET(require_map_quiz_source_visit,"mapQuizSourceVisit",2,map_quiz_source_visit)

Symbol four_color_quiz_checked_source_visit_body(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_quiz_require(s,QZ_CHECK),map=four_color_structure_require(s,SC_MAP),
   at=four_color_structure_require(s,SC_AT),len=require_list_length(s),visit=require_map_quiz_source_visit(s),
   darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *rows=P0(P1(R(X))),*row=A(at,rows,R(Y)),*tag=P0(row),*arity=P0(P1(row));
 const DefinitionExpr *start=P0(P1(P1(P1(P1(row))))),*test=P0(P1(P1(P1(P1(P1(row)))))),*m=U(map,P0(R(X)));
 const DefinitionExpr *active=AND(IN(R(Y),U(len,rows)),NOT(EQ(tag,ZERO)));
 const DefinitionExpr *value=A(visit,m,PAIR(tag,start));
 return E(IMP(AND(U(check,R(X)),active),AND(IN(test,U(darts,m)),
   AND(EQ(test,value),EQ(U(card,A(orbit,m,test)),arity)))));
}
Symbol four_color_quiz_checked_source_start_body(DefinitionState *s){
 Operations o=operations(s);Symbol check=four_color_quiz_require(s,QZ_CHECK),map=four_color_structure_require(s,SC_MAP),
  at=four_color_structure_require(s,SC_AT),len=require_list_length(s),darts=require_map_darts(s);
 const DefinitionExpr *rows=P0(P1(R(X))),*m=U(map,P0(R(X))),*row=A(at,rows,R(Y));
 const DefinitionExpr *start=P0(P1(P1(P1(P1(row)))));
 return E(IMP(AND(U(check,R(X)),IN(R(Y),U(len,rows))),IN(start,U(darts,m))));
}

/* Choose over face heads, so the same row is reused throughout each face. */
static Symbol quiz_source_face_assignment(DefinitionState *s,bool indexed){
 Operations o=operations(s);Symbol check=four_color_quiz_require(s,QZ_CHECK),map=four_color_structure_require(s,SC_MAP),
   read=four_color_structure_require(s,SC_AT),len=require_list_length(s),head=require_quiz_source_face_head(s),
   index=require_quiz_source_face_index(s),orbit=require_map_face_orbit(s),kernel=require_map_ring_kernel(s);
 const DefinitionExpr *data=P0(R(X)),*m=U(map,data),*rows=P0(P1(R(X))),*r=P0(P1(P1(P1(data))));
 const DefinitionExpr *region=A(kernel,m,r),*a=A(head,data,R(Y)),*i=indexed?R(Y):A(index,R(X),a);
 const DefinitionExpr *row=A(read,rows,i),*tag=P0(row),*test=P0(P1(P1(P1(P1(P1(row))))));
 const DefinitionExpr *active=AND(IN(i,U(len,rows)),NOT(EQ(tag,ZERO)));
 const DefinitionExpr *premise=AND(U(check,R(X)),indexed?active:IN(R(Y),region));
 const DefinitionExpr *value=indexed?AND(IN(test,region),EQ(A(index,R(X),A(head,data,test)),i)):
   AND(active,AND(IN(R(Y),A(orbit,m,test)),EQ(A(head,data,test),a)));
 return E(IMP(premise,value));
}
Symbol four_color_quiz_checked_face_assignment_body(DefinitionState *s){return quiz_source_face_assignment(s,false);}
Symbol four_color_quiz_checked_row_index_body(DefinitionState *s){return quiz_source_face_assignment(s,true);}

static Symbol quiz_occurrence_premise(DefinitionState *s){
 Operations o=operations(s);Symbol exact=require_part_map_exact_fit(s),darts=require_map_darts(s),
  valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),check=four_color_quiz_match_require(s,QM_CHECK);
 const DefinitionExpr *map=V0,*anchor=V1,*hub=P0(P1(R(Y))),*box=P0(P1(P1(R(Y))));
 const DefinitionExpr *eligible=AND(U(valid,map),AND(U(minimal,map),IN(anchor,U(darts,map))));
 return E(AND(eligible,AND(A(exact,box,PAIR(map,PAIR(anchor,hub))),U(check,R(Y)))));
}
GET(require_quiz_occurrence_premise,"quizOccurrencePremise",2,quiz_occurrence_premise)

static Symbol quiz_face_transport_data(DefinitionState *s){
 Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),
  target=require_map_quiz_visit_target(s);
 const DefinitionExpr *quiz=P0(P0(R(Y))),*data=P0(quiz),*row=A(at,P0(P1(quiz)),P1(R(Y)));
 const DefinitionExpr *test=P0(P1(P1(P1(P1(P1(row))))));
 return E(PAIR(PAIR(U(map,data),test),PAIR(V0,A(target,R(X),R(Y)))));
}
GET(require_quiz_face_transport_data,"quizFaceTransportData",2,quiz_face_transport_data)

static Symbol quiz_occurrence_value(DefinitionState *s){
 Operations o=operations(s);Symbol map=four_color_structure_require(s,SC_MAP),index=require_quiz_source_face_index(s),
  head=require_quiz_source_face_head(s),kernel=require_map_ring_kernel(s),args=require_quiz_face_transport_data(s),
  transport=require_map_face_cycle_transport(s);
 const DefinitionExpr *match=P0(R(Y)),*x=P1(R(Y)),*quiz=P0(match),*data=P0(quiz),*m=U(map,data),*r=P0(P1(P1(P1(data))));
 const DefinitionExpr *row=A(index,quiz,A(head,data,x)),*pair=A(args,R(X),PAIR(match,row));
 return E(ITE(IN(x,A(kernel,m,r)),A(transport,pair,x),V1));
}
GET(require_quiz_occurrence_value,"quizOccurrenceValue",2,quiz_occurrence_value)

static Symbol quiz_occurrence_map(DefinitionState *s){
 Operations o=operations(s);Symbol map=four_color_structure_require(s,SC_MAP),darts=require_map_darts(s),
  value=require_quiz_occurrence_value(s),graph=require_function_graph(s);
 const DefinitionExpr *source=U(map,P0(P0(R(Y))));
 return E(A(graph,U(darts,source),A(value,L(R(X)),PAIR(L(R(Y)),B))));
}
GET(require_quiz_occurrence_map,"quizOccurrenceGraph",2,quiz_occurrence_map)

static Symbol quiz_occurrence_environment(DefinitionState *s){
 Operations o=operations(s);Symbol map=four_color_structure_require(s,SC_MAP),graph=require_quiz_occurrence_map(s);
 const DefinitionExpr *data=P0(P0(R(Y))),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 return E(PAIR(PAIR(m,ring),PAIR(V0,A(graph,R(X),R(Y)))));
}
GET(require_quiz_occurrence_environment,"quizOccurrenceEnvironment",2,quiz_occurrence_environment)

static Symbol quiz_occurrence_start(DefinitionState *s){
 Operations o=operations(s);Symbol read=four_color_structure_require(s,SC_AT),location=require_map_quiz_location(s);
 const DefinitionExpr *match=P0(R(Y)),*i=P1(R(Y)),*rows=P0(P1(P0(match))),*locs=P0(P1(P1(P1(match))));
 const DefinitionExpr *row=A(read,rows,i),*start=P0(P1(P1(P1(P1(row)))));
 return E(PAIR(start,A(location,V0,PAIR(V1,A(read,locs,i)))));
}
GET(require_quiz_occurrence_start,"quizOccurrenceStart",2,quiz_occurrence_start)

static Symbol quiz_occurrence_corner(DefinitionState *s){
 Operations o=operations(s);Symbol env=require_quiz_occurrence_environment(s),starts=require_quiz_occurrence_start(s),corner=require_map_quiz_corner(s);
 return E(A(corner,A(env,R(X),P0(R(Y))),A(starts,R(X),R(Y))));
}
GET(require_quiz_occurrence_corner,"quizOccurrenceCorner",2,quiz_occurrence_corner)

Symbol four_color_quiz_occurrence_row_attachment_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),env=require_quiz_occurrence_environment(s),
  starts=require_quiz_occurrence_start(s),corner=require_quiz_occurrence_corner(s),result=require_map_quiz_corner_result(s),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),
  central=require_map_edge_central(s),graph=require_quiz_occurrence_map(s);
 const DefinitionExpr *match=P0(R(Y)),*i=P1(R(Y)),*quiz=P0(match),*rows=P0(P1(quiz));
 const DefinitionExpr *node=A(at,rows,i),*tag=P0(node),*test=P0(P1(P1(P1(P1(P1(node))))));
 const DefinitionExpr *active=AND(IN(i,U(len,rows)),NOT(EQ(tag,ZERO)));
 const DefinitionExpr *guard=AND(A(pred,R(X),match),AND(active,A(corner,R(X),R(Y))));
 const DefinitionExpr *space=A(env,R(X),match),*arguments=PAIR(tag,A(starts,R(X),R(Y)));
 const DefinitionExpr *C=A(central,PAIR(U(map,P0(quiz)),V0),A(graph,R(X),match));
 return E(IMP(guard,AND(IN(test,C),A(result,space,arguments))));
}

static Symbol quiz_source_corner_faces(DefinitionState *s){
 Operations o=operations(s);Symbol read=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),
  edge=require_map_edge(s),face=require_map_face(s),orbit=require_map_face_orbit(s),at=require_graph_apply(s),
  upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr *m=U(map,P0(R(X))),*row=A(read,P0(P1(R(X))),R(Y)),*y=P0(P1(P1(P1(P1(row)))));
 const DefinitionExpr *e=U(edge,m),*f=U(face,m),*x=A(at,f,A(at,e,y)),*ex=A(at,e,x);
 return E(A(upair,A(orbit,m,x),A(orbit,m,ex)));
}
GET(require_quiz_source_corner_faces,"quizSourceCornerFaces",2,quiz_source_corner_faces)

static Symbol quiz_source_root_faces(DefinitionState *s){
 Operations o=operations(s);Symbol read=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),
  orbit=require_map_face_orbit(s),upair=definition_symbol(s,"set.Upair");
 const DefinitionExpr *m=U(map,P0(R(X))),*rows=P0(P1(R(X))),*i=P0(P1(P1(R(X)))),*j=P0(P1(P1(P1(R(X)))));
 const DefinitionExpr *a=A(read,rows,i),*b=A(read,rows,j);
 const DefinitionExpr *x=P0(P1(P1(P1(P1(P1(a)))))),*y=P0(P1(P1(P1(P1(P1(b))))));
 return E(A(upair,A(orbit,m,x),A(orbit,m,y)));
}
GET(require_quiz_source_root_faces,"quizSourceRootFaces",1,quiz_source_root_faces)

/* X=(ambient,anchor), Y=(match,(parent row,child row)); corner faces of a
 * child are supported on the corner and the actual visit of the parent. */
Symbol four_color_quiz_occurrence_child_attachment_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),corner=require_quiz_occurrence_corner(s),
  read=four_color_structure_require(s,SC_AT),len=require_list_length(s),faces=require_quiz_source_corner_faces(s),
  parent=four_color_quiz_require(s,QZ_PARENT_ROW),map=four_color_structure_require(s,SC_MAP),orbit=require_map_face_orbit(s),
  join=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
 const DefinitionExpr *match=P0(R(Y)),*i=P0(P1(R(Y))),*j=P1(P1(R(Y))),*quiz=P0(match),*rows=P0(P1(quiz));
 const DefinitionExpr *parent_row=A(read,rows,i),*child_row=A(read,rows,j),*test=P0(P1(P1(P1(P1(P1(parent_row))))));
 const DefinitionExpr *old=PAIR(match,i),*next=PAIR(match,j),*relation=A(parent,i,PAIR(j,quiz));
 const DefinitionExpr *active_i=AND(IN(i,U(len,rows)),NOT(EQ(P0(parent_row),ZERO)));
 const DefinitionExpr *active_j=AND(IN(j,U(len,rows)),NOT(EQ(P0(child_row),ZERO)));
 const DefinitionExpr *guard=AND(A(pred,R(X),match),AND(active_i,AND(active_j,AND(relation,A(corner,R(X),old)))));
 const DefinitionExpr *support=A(join,A(faces,quiz,i),U(single,A(orbit,U(map,P0(quiz)),test)));
 return E(IMP(guard,AND(A(corner,R(X),next),SUBSET(A(faces,quiz,j),support))));
}

static Symbol quiz_occurrence_root_child(DefinitionState *s,bool right){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),corner=require_quiz_occurrence_corner(s),
  read=four_color_structure_require(s,SC_AT),len=require_list_length(s),corners=require_quiz_source_corner_faces(s),
  roots=require_quiz_source_root_faces(s),parent=four_color_quiz_require(s,QZ_PARENT_ROW);
 const DefinitionExpr *match=P0(R(Y)),*i=P1(R(Y)),*quiz=P0(match),*rows=P0(P1(quiz));
 const DefinitionExpr *root=right?P0(P1(P1(P1(quiz)))):P0(P1(P1(quiz)));
 const DefinitionExpr *active=AND(IN(i,U(len,rows)),NOT(EQ(P0(A(read,rows,i)),ZERO)));
 const DefinitionExpr *guard=AND(A(pred,R(X),match),AND(active,A(parent,root,PAIR(i,quiz))));
 return E(IMP(guard,AND(A(corner,R(X),PAIR(match,i)),SUBSET(A(corners,quiz,i),U(roots,quiz)))));
}
Symbol four_color_quiz_occurrence_left_root_child_body(DefinitionState *s){return quiz_occurrence_root_child(s,false);}
Symbol four_color_quiz_occurrence_right_root_child_body(DefinitionState *s){return quiz_occurrence_root_child(s,true);}

Symbol four_color_quiz_occurrence_forest_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),corner=require_quiz_occurrence_corner(s),
  read=four_color_structure_require(s,SC_AT),len=require_list_length(s);
 const DefinitionExpr *quiz=P0(R(Y)),*rows=P0(P1(quiz)),*lo=P0(P1(P1(quiz))),*hi=P0(P1(P1(P1(quiz))));
 const DefinitionExpr *root=OR(EQ(B,L(lo)),EQ(B,L(hi))),*tag=P0(A(read,L(rows),B));
 const DefinitionExpr *good=OR(root,A(corner,L(R(X)),PAIR(L(R(Y)),B)));
 return E(IMP(A(pred,R(X),R(Y)),AI(IN(B,L(U(len,rows))),IMP(NOT(EQ(tag,ZERO)),good))));
}

Symbol four_color_quiz_occurrence_central_cover_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),cover=require_map_preembedding_cover(s);
 const DefinitionExpr *data=P0(P0(R(Y))),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 const DefinitionExpr *problem=PAIR(m,PAIR(V0,A(kernel,m,ring)));
 return E(IMP(A(pred,R(X),R(Y)),A(cover,problem,A(graph,R(X),R(Y)))));
}

static Symbol quiz_source_face_suffix(DefinitionState *s){
 Operations o=operations(s);Symbol read=four_color_structure_require(s,SC_AT),len=require_list_length(s),
  map=four_color_structure_require(s,SC_MAP),orbit=require_map_face_orbit(s),roots=require_quiz_source_root_faces(s),
  select=require_select(s),join=definition_symbol(s,"set.Union2"),
  image=definition_symbol(s,"set.Image");
 const DefinitionExpr *rows=P0(P1(R(X))),*n=U(len,rows),*m=U(map,P0(R(X))),*row=A(read,L(rows),B);
 const DefinitionExpr *active=NOT(EQ(P0(row),ZERO)),*test=P0(P1(P1(P1(P1(P1(row))))));
 const DefinitionExpr *remaining=SELECT(n,NOT(IN(B,L(R(Y))))),*suffix=SELECT(remaining,active);
 return E(A(join,U(roots,R(X)),A(image,suffix,A(orbit,L(m),test))));
}
GET(require_quiz_source_face_suffix,"quizSourceFaceSuffix",2,quiz_source_face_suffix)

Symbol four_color_quiz_source_suffix_end_body(DefinitionState *s){
 Operations o=operations(s);Symbol suffix=require_quiz_source_face_suffix(s),len=require_list_length(s),roots=require_quiz_source_root_faces(s);
 return E(EQ(A(suffix,R(X),U(len,P0(P1(R(X))))),U(roots,R(X))));
}
Symbol four_color_quiz_source_suffix_step_body(DefinitionState *s){
 Operations o=operations(s);Symbol suffix=require_quiz_source_face_suffix(s),len=require_list_length(s),
  read=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),orbit=require_map_face_orbit(s),
  succ=require_successor(s),single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2");
 const DefinitionExpr *rows=P0(P1(R(X))),*row=A(read,rows,R(Y)),*tag=P0(row);
 const DefinitionExpr *test=P0(P1(P1(P1(P1(P1(row)))))),*m=U(map,P0(R(X)));
 const DefinitionExpr *next=A(suffix,R(X),U(succ,R(Y))),*entry=U(single,A(orbit,m,test));
 return E(IMP(IN(R(Y),U(len,rows)),EQ(A(suffix,R(X),R(Y)),ITE(EQ(tag,ZERO),next,A(join,next,entry)))));
}
Symbol four_color_quiz_source_suffix_entry_body(DefinitionState *s){
 Operations o=operations(s);Symbol suffix=require_quiz_source_face_suffix(s),len=require_list_length(s),
  read=four_color_structure_require(s,SC_AT),map=four_color_structure_require(s,SC_MAP),orbit=require_map_face_orbit(s);
 const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*rows=P0(P1(R(X))),*row=A(read,rows,j);
 const DefinitionExpr *tag=P0(row),*test=P0(P1(P1(P1(P1(P1(row)))))),*m=U(map,P0(R(X)));
 const DefinitionExpr *guard=AND(IN(j,U(len,rows)),AND(NOT(IN(j,i)),NOT(EQ(tag,ZERO))));
 return E(IMP(guard,IN(A(orbit,m,test),A(suffix,R(X),i))));
}
Symbol four_color_quiz_source_suffix_monotone_body(DefinitionState *s){
 Operations o=operations(s);Symbol suffix=require_quiz_source_face_suffix(s);
 const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y));
 return E(IMP(SUBSET(i,j),SUBSET(A(suffix,R(X),j),A(suffix,R(X),i))));
}

Symbol four_color_quiz_occurrence_supported_corners_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),corners=require_quiz_source_corner_faces(s),
  suffix=require_quiz_source_face_suffix(s),read=four_color_structure_require(s,SC_AT),len=require_list_length(s),
  succ=require_successor(s);
 const DefinitionExpr *quiz=P0(R(Y)),*rows=P0(P1(quiz)),*lo=P0(P1(P1(quiz))),*hi=P0(P1(P1(P1(quiz))));
 const DefinitionExpr *root=OR(EQ(B,L(lo)),EQ(B,L(hi))),*tag=P0(A(read,L(rows),B));
 const DefinitionExpr *support=SUBSET(A(corners,L(quiz),B),A(suffix,L(quiz),U(succ,B)));
 return E(IMP(A(pred,R(X),R(Y)),AI(IN(B,L(U(len,rows))),IMP(NOT(EQ(tag,ZERO)),OR(root,support)))));
}

Symbol four_color_quiz_occurrence_suffix_kernel_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),suffix=require_quiz_source_face_suffix(s),
  map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),bigunion=definition_symbol(s,"set.Bigunion");
 const DefinitionExpr *quiz=P0(R(Y)),*data=P0(quiz),*ring=P0(P1(P1(P1(data))));
 return E(IMP(A(pred,R(X),R(Y)),EQ(U(bigunion,A(suffix,quiz,ZERO)),A(kernel,U(map,data),ring))));
}

Symbol four_color_quiz_occurrence_connected_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),connected=require_map_preembedding_connected(s);
 const DefinitionExpr *data=P0(P0(R(Y))),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 const DefinitionExpr *problem=PAIR(m,PAIR(V0,A(kernel,m,ring)));
 return E(IMP(A(pred,R(X),R(Y)),A(connected,problem,A(graph,R(X),R(Y)))));
}

Symbol four_color_quiz_match_occurrence_body(DefinitionState *s){
 Operations o=operations(s);Symbol pred=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  map=four_color_structure_require(s,SC_MAP),occurs=require_map_configuration_occurs(s);
 const DefinitionExpr *data=P0(P0(R(Y))),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 return E(IMP(A(pred,R(X),R(Y)),A(occurs,PAIR(m,ring),PAIR(V0,A(graph,R(X),R(Y))))));
}

Symbol four_color_quiz_source_check_factors_body(DefinitionState *s){
 Operations o=operations(s);Symbol dense=four_color_structure_require(s,SC_CHECK),
  full=four_color_quiz_require(s,QZ_CHECK),local=four_color_quiz_require(s,QZ_LOCAL);
 const DefinitionExpr *quiz=PAIR(R(X),R(Y));
 return E(EQ(U(full,quiz),AND(U(dense,R(X)),U(local,quiz))));
}

Symbol four_color_quiz_occurrence_point_body(DefinitionState *s){
 Operations o=operations(s);Symbol premise=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),darts=require_map_darts(s),
  face=require_map_face(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s);
 const DefinitionExpr *match=P0(R(Y)),*x=P1(R(Y)),*data=P0(P0(match)),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 const DefinitionExpr *h=A(graph,R(X),match),*hx=A(at,h,x),*f=U(face,m),*F=U(face,V0);
 return E(IMP(AND(A(premise,R(X),match),IN(x,A(kernel,m,ring))),AND(IN(hx,U(darts,V0)),
  AND(EQ(A(at,h,A(at,f,x)),A(at,F,hx)),EQ(U(card,A(orbit,m,x)),U(card,A(orbit,V0,hx)))))));
}

/* X=(ambient,live anchor), Y=ordinary native match data. */
Symbol four_color_quiz_occurrence_face_morphism_body(DefinitionState *s){
 Operations o=operations(s);Symbol premise=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),fn=require_function(s),
  domain=require_function_domain(s),darts=require_map_darts(s),typed=require_map_preembedding_typed(s),
  faces=require_map_preembedding_faces(s),arities=require_map_preembedding_arities(s);
 const DefinitionExpr *data=P0(P0(R(Y))),*m=U(map,data),*ring=P0(P1(P1(P1(data))));
 const DefinitionExpr *h=A(graph,R(X),R(Y)),*problem=PAIR(m,PAIR(V0,A(kernel,m,ring)));
 return E(IMP(A(premise,R(X),R(Y)),AND(U(fn,h),AND(EQ(U(domain,h),U(darts,m)),
  AND(A(typed,problem,h),AND(A(faces,problem,h),A(arities,problem,h)))))));
}
/* Y=(match data,row index). The row’s images meet at the specified visit darts. */
Symbol four_color_quiz_occurrence_visit_image_body(DefinitionState *s){
 Operations o=operations(s);Symbol premise=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  target=require_map_quiz_visit_target(s),map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),
  read=four_color_structure_require(s,SC_AT),len=require_list_length(s),apply=require_graph_apply(s);
 const DefinitionExpr *match=P0(R(Y)),*i=P1(R(Y)),*quiz=P0(match),*data=P0(quiz),*rows=P0(P1(quiz));
 const DefinitionExpr *row=A(read,rows,i),*test=P0(P1(P1(P1(P1(P1(row))))));
 const DefinitionExpr *active=AND(IN(i,U(len,rows)),NOT(EQ(P0(row),ZERO)));
 const DefinitionExpr *region=A(kernel,U(map,data),P0(P1(P1(P1(data)))));
 return E(IMP(AND(A(premise,R(X),match),active),AND(IN(test,region),
  EQ(A(apply,A(graph,R(X),match),test),A(target,R(X),PAIR(match,i))))));
}

Symbol four_color_quiz_occurrence_roots_body(DefinitionState *s){
 Operations o=operations(s);Symbol premise=require_quiz_occurrence_premise(s),graph=require_quiz_occurrence_map(s),
  map=four_color_structure_require(s,SC_MAP),kernel=require_map_ring_kernel(s),read=four_color_structure_require(s,SC_AT),
  edge=require_map_edge(s),at=require_graph_apply(s),central=require_map_edge_central(s);
 const DefinitionExpr *quiz=P0(R(Y)),*data=P0(quiz),*m=U(map,data),*rows=P0(P1(quiz));
 const DefinitionExpr *left=A(read,rows,P0(P1(P1(quiz)))),*right=A(read,rows,P0(P1(P1(P1(quiz)))));
 const DefinitionExpr *x=P0(P1(P1(P1(P1(P1(left)))))),*y=P0(P1(P1(P1(P1(P1(right))))));
 const DefinitionExpr *K=A(kernel,m,P0(P1(P1(P1(data))))),*h=A(graph,R(X),R(Y)),*C=A(central,PAIR(m,V0),h);
 const DefinitionExpr *mate=EQ(A(at,U(edge,m),x),y);
 return E(IMP(A(premise,R(X),R(Y)),AND(mate,AND(AND(IN(x,K),IN(y,K)),AND(IN(x,C),IN(y,C))))));
}

Symbol four_color_quiz_checked_row_parent_body(DefinitionState *s){
 Operations o=operations(s);Symbol length=require_list_length(s),check=four_color_quiz_require(s,QZ_CHECK),
  parent=four_color_quiz_require(s,QZ_PARENT_ROW);
 const DefinitionExpr *n=U(length,P0(P1(R(X)))),*left=P0(P1(P1(R(X)))),*right=P0(P1(P1(P1(R(X)))));
 const DefinitionExpr *root=OR(EQ(R(Y),left),EQ(R(Y),right));
 const DefinitionExpr *premise=AND(U(check,R(X)),AND(IN(R(Y),n),NOT(root)));
 return E(IMP(premise,EA(IN(B,L(n)),AND(IN(L(R(Y)),B),A(parent,B,PAIR(L(R(Y)),L(R(X))))))));
}

/* X=(ambient,anchor), Y=(match,(parent row,child row)). The last premise
 * is one of the two arms of the existing quizParentRow predicate. */
static Symbol quiz_occurrence_child(DefinitionState *s,bool left){
 Operations o=operations(s);Symbol premise=require_quiz_occurrence_premise(s),len=require_list_length(s),
  map=four_color_structure_require(s,SC_MAP),read=four_color_structure_require(s,SC_AT),
  location=require_map_quiz_location(s),node=require_map_node(s),edge=require_map_edge(s),at=require_graph_apply(s);
 const DefinitionExpr *match=P0(R(Y)),*i=P0(P1(R(Y))),*j=P1(P1(R(Y))),*quiz=P0(match),*rows=P0(P1(quiz));
 const DefinitionExpr *parent=A(read,rows,i),*child=A(read,rows,j),*tag=P0(parent);
 const DefinitionExpr *pi=left?P0(P1(P1(parent))):P0(P1(P1(P1(parent))));
 Symbol single=tag_number(s,left?2:3),branch=tag_number(s,4),bent=tag_number(s,left?5:6);
 const DefinitionExpr *has=OR(EQ(tag,R(single)),OR(EQ(tag,R(branch)),EQ(tag,R(bent))));
 const DefinitionExpr *active_i=AND(IN(i,U(len,rows)),NOT(EQ(tag,ZERO)));
 const DefinitionExpr *active_j=AND(IN(j,U(len,rows)),NOT(EQ(P0(child),ZERO)));
 const DefinitionExpr *valid=AND(A(premise,R(X),match),AND(active_i,AND(active_j,AND(has,EQ(pi,j)))));
 const DefinitionExpr *locs=P0(P1(P1(P1(match)))),*src=U(map,P0(quiz)),*dst=V0,*anchor=V1;
 const DefinitionExpr *base[]={P0(P1(P1(P1(P1(parent))))),A(location,dst,PAIR(anchor,A(read,locs,i)))};
 const DefinitionExpr *next[]={P0(P1(P1(P1(P1(child))))),A(location,dst,PAIR(anchor,A(read,locs,j)))};
 const DefinitionExpr *maps[]={src,dst};
 Symbol outputs[2];
 for(unsigned k=0;k<2;++k){
  const DefinitionExpr *e=U(edge,maps[k]),*n=U(node,maps[k]);
  const DefinitionExpr *inside=left?A(at,n,base[k]):base[k];
  const DefinitionExpr *once=A(at,n,A(at,e,inside));
  const DefinitionExpr *again=left?A(at,n,once):once;
  const DefinitionExpr *twice=A(at,n,A(at,e,again));
  outputs[k]=E(EQ(next[k],ITE(EQ(tag,R(bent)),twice,once)));
 }
 return E(IMP(valid,AND(R(outputs[0]),R(outputs[1]))));
}
Symbol four_color_quiz_occurrence_child_left_body(DefinitionState *s){return quiz_occurrence_child(s,true);}
Symbol four_color_quiz_occurrence_child_right_body(DefinitionState *s){return quiz_occurrence_child(s,false);}
