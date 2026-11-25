#include "internal.h"
#include "structure.h"
#include "contracts.h"
#include "embedding.h"
/* All local expression variables below have function lifetime. F selects a
 * field of free data Y; binder rebasing occurs only in the common fold. */
static Symbol field(DefinitionState*s,Symbol base,unsigned i) {
 Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 while(i--)base=definition_unary(s,p1,base);
 return definition_unary(s,p0,base);
}
#define G(i) four_color_structure_require(s,i)
static Symbol table_view(DefinitionState*s,unsigned n,Symbol path) {
 Symbol zero=definition_symbol(s,"bool.False");
 if(!n)return zero;
 if(n==1)return definition_term(s,require_list_cons(s),path,zero);
 Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
 Symbol left_path=definition_unary(s,p0,path);
 Symbol right_path=definition_unary(s,p1,path);
 Symbol left=table_view(s,n/2,left_path);
 Symbol right=table_view(s,n-n/2,right_path);
 return definition_term(s,require_list_concat(s),left,right);
}
Symbol four_color_table_view(DefinitionState*s,unsigned n) {
 return table_view(s,n,X);
}
#define F(i) R(data_fields[i])
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define SU(a) U(succ,a)
#define NUM1 SU(ZERO)
#define NUM2 SU(NUM1)
#define NUM3 SU(NUM2)
#define NUM4 SU(NUM3)
#define LESS(a,b) A(lt,a,b)
#define CNT(a,b) A(count,LEN(a),PAIR(a,b))
#define HAS(a,b) NOT(EQ(CNT(a,b),ZERO))
#define INT(a,b) A(inter,LEN(a),PAIR(a,b))
#define COMMON Symbol data_fields[SC_FIELDS];for(unsigned data_i=0;data_i<SC_FIELDS;++data_i)data_fields[data_i]=field(s,Y,data_i);(void)data_fields;Operations o=operations(s);Symbol at=G(SC_AT),len=require_list_length(s),succ=require_natural_successor(s),lt=G(SC_LT),count=G(SC_COUNT),inter=G(SC_INTER);(void)o;(void)at;(void)len;(void)succ;(void)lt;(void)count;(void)inter
static Symbol at_body(DefinitionState*s) {
 Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),nat=require_to_nat(s),apply=require_graph_apply(s);
 return E(ITE(IN(U(nat,R(Y)),U(len,R(X))),A(apply,U(norm,R(X)),U(nat,R(Y))),ZERO));
}
static Symbol lt_body(DefinitionState*s) {Operations o=operations(s);Symbol nat=require_to_nat(s);/* Membership in an ordinal also checks that X is a natural. Do not
 * silently clamp an invalid table entry to zero. */return E(IN(R(X),U(nat,R(Y))));}
static Symbol add_body(DefinitionState*s) {Operations o=operations(s);Symbol rec=require_natural_recursion(s),nat=require_to_nat(s),succ=require_natural_successor(s);return E(A(rec,PAIR(U(nat,R(Y)),R(X)),U(succ,P1(B))));}
static Symbol sub_body(DefinitionState*s) {Operations o=operations(s);Symbol rec=require_natural_recursion(s),nat=require_to_nat(s),big=definition_symbol(s,"set.Bigunion");return E(A(rec,PAIR(U(nat,R(X)),R(Y)),U(big,P1(B))));}
static Symbol count_row(DefinitionState*s) {Operations o=operations(s);Symbol at=G(SC_AT);return E(EQ(AT(P0(R(Y)),R(X)),P1(R(Y))));}
static Symbol inter_row(DefinitionState*s) {Operations o=operations(s);Symbol at=G(SC_AT),len=require_list_length(s),count=G(SC_COUNT);return E(HAS(P1(R(Y)),AT(P0(R(Y)),R(X))));}
static Symbol cycle_row(DefinitionState*s) {
 COMMON;const DefinitionExpr *c=P0(R(Y)),*p=P1(R(Y)),*v=AT(c,R(X)),*j=ITE(EQ(SU(R(X)),LEN(c)),ZERO,SU(R(X)));
 return E(AND(LESS(v,LEN(p)),AND(EQ(CNT(c,v),NUM1),EQ(AT(p,v),AT(c,j)))));
}
static Symbol cycle_body(DefinitionState*s) {Operations o=operations(s);Symbol len=require_list_length(s),scan=G(SC_CYCLE_ALL);return E(AND(NOT(EQ(LEN(R(X)),ZERO)),A(scan,LEN(R(X)),PAIR(R(X),R(Y)))));}
static Symbol dart_core(DefinitionState*s,bool indexed) {
 COMMON;Symbol cycle=indexed?0:G(SC_CYCLE);
 const DefinitionExpr *n=LEN(F(SC_EDGE)),*e=AT(F(SC_EDGE),R(X)),*nd=AT(F(SC_NODE),R(X)),*f=AT(F(SC_FACE),R(X)),
  *no=AT(F(SC_NODE_ORBITS),R(X)),*fo=AT(F(SC_FACE_ORBITS),R(X)),*q=AT(F(SC_LABEL),R(X)),
  *p=AT(F(SC_PARENT),R(X)),*rank=AT(F(SC_RANK),R(X));
 Symbol permutations=E(AND(LESS(e,n),AND(LESS(nd,n),AND(LESS(f,n),AND(NOT(EQ(e,R(X))),AND(EQ(AT(F(SC_EDGE),e),R(X)),EQ(AT(F(SC_NODE),AT(F(SC_FACE),e)),R(X))))))));
 Symbol orbits=indexed?E(AND(NOT(EQ(AT(fo,ZERO),AT(AT(F(SC_FACE_ORBITS),e),ZERO))),AND(LESS(q,LEN(F(SC_REPS))),EQ(AT(fo,ZERO),AT(F(SC_REPS),q))))):E(AND(A(cycle,no,F(SC_NODE)),AND(A(cycle,fo,F(SC_FACE)),AND(HAS(no,R(X)),AND(HAS(fo,R(X)),AND(NOT(HAS(fo,e)),AND(LESS(q,LEN(F(SC_REPS))),EQ(AT(fo,ZERO),AT(F(SC_REPS),q)))))))));
 Symbol connection=E(AND(LESS(rank,n),ITE(EQ(R(X),ZERO),EQ(rank,ZERO),AND(LESS(p,n),AND(LESS(AT(F(SC_RANK),p),rank),OR(EQ(p,e),OR(EQ(p,nd),EQ(p,f))))))));
 Symbol quasi=E(OR(HAS(F(SC_RING),R(X)),EQ(LEN(no),NUM3)));
 const DefinitionExpr *w=AT(F(SC_RADIUS),R(X)),*z=P0(w),*a=P0(P1(w)),*b=P1(P1(w)),*center=F(SC_CENTER),*oz=AT(F(SC_FACE_ORBITS),z);
 Symbol radius=indexed?E(OR(NOT(EQ(INT(fo,F(SC_RING)),ZERO)),AND(LESS(z,n),AND(LESS(a,n),AND(LESS(b,n),AND(EQ(INT(oz,F(SC_RING)),ZERO),AND(EQ(AT(AT(F(SC_FACE_ORBITS),center),ZERO),AT(AT(F(SC_FACE_ORBITS),a),ZERO)),AND(EQ(AT(oz,ZERO),AT(AT(F(SC_FACE_ORBITS),AT(F(SC_EDGE),a)),ZERO)),AND(EQ(AT(fo,ZERO),AT(AT(F(SC_FACE_ORBITS),b),ZERO)),EQ(AT(oz,ZERO),AT(AT(F(SC_FACE_ORBITS),AT(F(SC_EDGE),b)),ZERO))))))))))):E(OR(NOT(EQ(INT(fo,F(SC_RING)),ZERO)),AND(LESS(z,n),AND(LESS(a,n),AND(LESS(b,n),AND(EQ(INT(oz,F(SC_RING)),ZERO),AND(HAS(AT(F(SC_FACE_ORBITS),center),a),AND(HAS(oz,AT(F(SC_EDGE),a)),AND(HAS(fo,b),HAS(oz,AT(F(SC_EDGE),b)))))))))));
 /* Once indexed partitions are established, membership of a bounded dart
  * in an orbit is equality of representatives, not another list search. */
 Symbol heads=E(AND(EQ(AT(AT(F(SC_NODE_ORBITS),nd),ZERO),AT(no,ZERO)),EQ(AT(AT(F(SC_FACE_ORBITS),f),ZERO),AT(fo,ZERO))));
 return E(AND(indexed?ONE:R(heads),AND(R(permutations),AND(R(orbits),AND(R(connection),AND(R(quasi),R(radius)))))));
}
static Symbol dart_row(DefinitionState*s){return dart_core(s,false);}
static Symbol indexed_dart_row(DefinitionState*s){return dart_core(s,true);}
/* The indexed radius test depends on the face and its witness, not on the
 * particular dart naming that face. This view lets a proof compiler share
 * the complete test. It does not replace or weaken the public checker. */
static Symbol indexed_radius_body(DefinitionState*s) {
 Operations o=operations(s);Symbol at=G(SC_AT),len=require_list_length(s),lt=G(SC_LT),inter=G(SC_INTER);
 Symbol data=E(P1(R(Y))),edge=field(s,data,SC_EDGE),faces=field(s,data,SC_FACE_ORBITS),
  ring=field(s,data,SC_RING),center=field(s,data,SC_CENTER);
 const DefinitionExpr *fo=R(X),*w=P0(R(Y)),*z=P0(w),*a=P0(P1(w)),*b=P1(P1(w)),
  *oz=AT(R(faces),z),*n=LEN(R(edge));
 return E(OR(NOT(EQ(INT(fo,R(ring)),ZERO)),AND(LESS(z,n),AND(LESS(a,n),AND(LESS(b,n),
  AND(EQ(INT(oz,R(ring)),ZERO),AND(EQ(AT(AT(R(faces),R(center)),ZERO),AT(AT(R(faces),a),ZERO)),
  AND(EQ(AT(oz,ZERO),AT(AT(R(faces),AT(R(edge),a)),ZERO)),
  AND(EQ(AT(fo,ZERO),AT(AT(R(faces),b),ZERO)),EQ(AT(oz,ZERO),AT(AT(R(faces),AT(R(edge),b)),ZERO)))))))))));
}
Symbol four_color_indexed_radius_application(DefinitionState*s) {
 static const DefinitionRecipe recipe={"definition.fourcolor.structure.indexedRadius.v1","structureIndexedRadius",2,0,indexed_radius_body,NULL};
 Symbol radius=definition_require(s,&recipe),at=G(SC_AT);
 Symbol faces=field(s,Y,SC_FACE_ORBITS),witnesses=field(s,Y,SC_RADIUS);
 Symbol face=definition_term(s,at,faces,X),witness=definition_term(s,at,witnesses,X);
 Symbol arguments=definition_term(s,definition_symbol(s,"bool.Pair"),witness,Y);
 return definition_term(s,radius,face,arguments);
}
static Symbol node_head_row(DefinitionState*s) {COMMON;return E(EQ(AT(AT(F(SC_NODE_ORBITS),R(X)),ZERO),R(X)));}
static Symbol face_head_row(DefinitionState*s) {COMMON;return E(EQ(AT(AT(F(SC_FACE_ORBITS),R(X)),ZERO),R(X)));}
static Symbol edge_head_row(DefinitionState*s) {COMMON;return E(LESS(AT(F(SC_EDGE),R(X)),R(X)));}
static Symbol ring_row(DefinitionState*s) {
 COMMON;const DefinitionExpr *r=F(SC_RING),*v=AT(r,R(X)),*fo=AT(F(SC_FACE_ORBITS),v),*j=ITE(EQ(SU(R(X)),LEN(r)),ZERO,SU(R(X)));
 return E(AND(LESS(v,LEN(F(SC_EDGE))),AND(EQ(INT(r,fo),NUM1),AND(EQ(AT(F(SC_NODE),v),AT(r,j)),AND(LESS(NUM2,LEN(fo)),AND(LESS(LEN(fo),SU(SU(SU(NUM4)))),EQ(AT(F(SC_RING_LABELS),R(X)),AT(F(SC_LABEL),v))))))));
}
static Symbol contract_row(DefinitionState*s) {
 COMMON;Symbol add=G(SC_ADD);const DefinitionExpr *c=AT(F(SC_CONTRACT),R(X)),*e=AT(F(SC_EDGE),c),*twice=A(add,R(X),R(X)),*labels=AT(F(SC_CONTRACT_LABELS),R(X)),*a=AT(F(SC_LABEL),c),*b=AT(F(SC_LABEL),e);
 return E(AND(LESS(c,LEN(F(SC_EDGE))),AND(EQ(AT(F(SC_ENDS),twice),c),AND(EQ(AT(F(SC_ENDS),SU(twice)),e),OR(AND(EQ(P0(labels),a),EQ(P1(labels),b)),AND(EQ(P0(labels),b),EQ(P1(labels),a)))))));
}
static Symbol end_row(DefinitionState*s) {COMMON;const DefinitionExpr*v=AT(F(SC_ENDS),R(X));return E(AND(LESS(v,LEN(F(SC_EDGE))),AND(NOT(HAS(F(SC_RING),v)),EQ(INT(F(SC_ENDS),AT(F(SC_NODE_ORBITS),v)),NUM1))));}
static Symbol incidence_row(DefinitionState*s) {COMMON;const DefinitionExpr *v=AT(AT(F(SC_FACE_ORBITS),P0(F(SC_TRIAD))),R(X));return E(NOT(EQ(INT(AT(F(SC_FACE_ORBITS),AT(F(SC_EDGE),v)),F(SC_ENDS)),ZERO)));}
static Symbol nonadj_row(DefinitionState*s) {COMMON;const DefinitionExpr *v=AT(AT(F(SC_FACE_ORBITS),P0(F(SC_TRIAD))),R(X));return E(NOT(HAS(AT(F(SC_FACE_ORBITS),P1(F(SC_TRIAD))),AT(F(SC_EDGE),v))));}
/* Adjacency folds over the source face, data=(from,(to,full data)). */
static Symbol adj_row(DefinitionState*s) {
 Operations o=operations(s);Symbol at=G(SC_AT);Symbol data=E(P1(P1(R(Y))));
 Symbol orbits=field(s,data,SC_FACE_ORBITS),reps=field(s,data,SC_REPS),edge=field(s,data,SC_EDGE),labels=field(s,data,SC_LABEL);
 const DefinitionExpr *v=AT(AT(R(orbits),AT(R(reps),P0(R(Y)))),R(X));
 return E(EQ(AT(R(labels),AT(R(edge),v)),P0(P1(R(Y)))));
}
/* Pair row: X=to, Y=(from,full data). */
static Symbol pair_row(DefinitionState*s) {
 COMMON;Symbol data=E(P1(R(Y))),reps=field(s,data,SC_REPS),orbits=field(s,data,SC_FACE_ORBITS),neighbors=field(s,data,SC_NEIGHBORS),adj=G(SC_ADJ_COUNT);
 const DefinitionExpr *orbit=AT(R(orbits),AT(R(reps),P0(R(Y)))),*present=NOT(EQ(A(adj,LEN(orbit),PAIR(P0(R(Y)),PAIR(R(X),R(data)))),ZERO));
 return E(EQ(HAS(AT(R(neighbors),P0(R(Y))),R(X)),present));
}
static Symbol bound_row(DefinitionState*s) { COMMON;return E(LESS(AT(P0(R(Y)),R(X)),P1(R(Y))));}
static Symbol vertex_core(DefinitionState*s,bool full) {
 COMMON;Symbol pairs=full?G(SC_PAIR_ALL):0,bounds=G(SC_BOUND_ALL);const DefinitionExpr *rep=AT(F(SC_REPS),R(X));
 Symbol bounded=E(A(bounds,LEN(AT(F(SC_NEIGHBORS),R(X))),PAIR(AT(F(SC_NEIGHBORS),R(X)),LEN(F(SC_REPS)))));
 return E(AND(R(bounded),AND(LESS(rep,LEN(F(SC_EDGE))),AND(EQ(AT(F(SC_LABEL),rep),R(X)),AND(EQ(AT(AT(F(SC_FACE_ORBITS),rep),ZERO),rep),(full?A(pairs,LEN(F(SC_REPS)),PAIR(R(X),R(Y))):ONE))))));
}
static Symbol vertex_row(DefinitionState*s){return vertex_core(s,true);}
static Symbol sparse_vertex_row(DefinitionState*s){return vertex_core(s,false);}
static Symbol check_core(DefinitionState*s,Symbol vertices,Symbol darts,bool cardinal_euler) {
 COMMON;Symbol add=G(SC_ADD),ds=darts,rs=G(SC_RING_ALL),cs=G(SC_CONTRACT_ALL),es=G(SC_END_ALL),vs=vertices;
 Symbol nc=0,fc=0,ec=0;
 if(!cardinal_euler){nc=G(SC_NODE_HEAD_COUNT);fc=G(SC_FACE_HEAD_COUNT);ec=G(SC_EDGE_HEAD_COUNT);}
 Symbol ic=G(SC_INCIDENCE_COUNT),na=G(SC_NONADJ_ALL);
 /* Public checker is unary: construct with data in Y, then substitute X. */
 const DefinitionExpr *n=LEN(F(SC_EDGE)),*r=LEN(F(SC_RING)),*c=LEN(F(SC_CONTRACT)),*center=F(SC_CENTER),*t=P0(F(SC_TRIAD)),*e=P1(F(SC_TRIAD));
 Symbol lengths=E(AND(LESS(ZERO,n),AND(EQ(LEN(F(SC_NODE)),n),AND(EQ(LEN(F(SC_FACE)),n),AND(EQ(LEN(F(SC_NODE_ORBITS)),n),AND(EQ(LEN(F(SC_FACE_ORBITS)),n),AND(EQ(LEN(F(SC_PARENT)),n),AND(EQ(LEN(F(SC_RANK)),n),AND(EQ(LEN(F(SC_RADIUS)),n),EQ(LEN(F(SC_LABEL)),n))))))))));
 Symbol euler;
 if(cardinal_euler){
  const DefinitionExpr *v=LEN(F(SC_REPS)),*twice=A(add,v,v);
  euler=E(EQ(A(add,A(add,n,A(add,r,r)),SU(SU(NUM4))),A(add,A(add,twice,twice),twice)));
 }else euler=E(EQ(A(add,A(add,A(nc,n,R(Y)),A(fc,n,R(Y))),A(ec,n,R(Y))),A(add,n,NUM2)));
 Symbol shapes=E(AND(A(ds,n,R(Y)),AND(A(rs,r,R(Y)),AND(A(cs,c,R(Y)),AND(A(es,LEN(F(SC_ENDS)),R(Y)),A(vs,LEN(F(SC_REPS)),R(Y)))))));
 Symbol bounds=E(AND(LESS(NUM2,r),AND(LESS(ZERO,c),AND(LESS(c,SU(NUM4)),AND(EQ(LEN(F(SC_ENDS)),A(add,c,c)),AND(EQ(LEN(F(SC_RING_LABELS)),r),AND(EQ(LEN(F(SC_CONTRACT_LABELS)),c),AND(EQ(LEN(F(SC_NEIGHBORS)),LEN(F(SC_REPS))),AND(LESS(center,n),EQ(INT(AT(F(SC_FACE_ORBITS),center),F(SC_RING)),ZERO))))))))));
 Symbol triad=E(OR(NOT(EQ(c,NUM4)),AND(LESS(t,n),AND(LESS(e,n),AND(EQ(INT(AT(F(SC_FACE_ORBITS),t),F(SC_RING)),ZERO),AND(HAS(F(SC_ENDS),e),AND(LESS(NUM2,A(ic,LEN(AT(F(SC_FACE_ORBITS),t)),R(Y))),A(na,LEN(AT(F(SC_FACE_ORBITS),t)),R(Y)))))))));
 Symbol body=E(AND(R(lengths),AND(R(bounds),AND(R(euler),AND(R(shapes),R(triad))))));
 return definition_term(s,body,X,X);
}
static Symbol check_body(DefinitionState*s){return check_core(s,G(SC_VERTEX_ALL),G(SC_DART_ALL),false);}
static Symbol map_body(DefinitionState*s) {
 Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s);
 Symbol e=field(s,X,SC_EDGE),n=field(s,X,SC_NODE),f=field(s,X,SC_FACE);
 return E(PAIR(U(len,R(e)),PAIR(U(norm,R(e)),PAIR(U(norm,R(n)),U(norm,R(f))))));
}
static Symbol graph_body(DefinitionState*s) {
 Operations o=operations(s);Symbol len=require_list_length(s),at=G(SC_AT),iu=definition_symbol(s,"set.Iunion"),image=definition_symbol(s,"set.Image"),range=require_function_image(s),norm=require_to_list(s),upair=definition_symbol(s,"set.Upair");
 Symbol reps=field(s,X,SC_REPS),neighbors=field(s,X,SC_NEIGHBORS);
 return E(PAIR(LEN(R(reps)),A(iu,LEN(R(reps)),A(image,U(range,U(norm,AT(L(R(neighbors)),B))),A(upair,L(B),B)))));
}
static Symbol conclusion(DefinitionState*s) {
 Operations o=operations(s);Symbol map=G(SC_MAP),graph=G(SC_GRAPH),valid=require_is_finite_map(s),emb=require_map_embeddable(s),contract=require_map_valid_contract(s),len=require_list_length(s),at=G(SC_AT),image=definition_symbol(s,"set.Image"),iu=definition_symbol(s,"set.Iunion"),upair=definition_symbol(s,"set.Upair"),fn=require_function_graph(s);
 Symbol ring=field(s,X,SC_RING),c=field(s,X,SC_CONTRACT),labels=field(s,X,SC_LABEL),edge=field(s,X,SC_EDGE),reps=field(s,X,SC_REPS),rl=field(s,X,SC_RING_LABELS);
 const DefinitionExpr *label=AT(L(R(labels)),B),*mate=AT(L(R(labels)),AT(L(R(edge)),B));
 Symbol dual=E(PAIR(LEN(R(reps)),A(image,LEN(R(edge)),A(upair,label,mate))));
 Symbol mapped_ring=E(A(fn,U(len,R(ring)),AT(L(R(labels)),AT(L(R(ring)),B))));
 Symbol given=field(s,X,SC_CONTRACT_LABELS),range=require_function_image(s);
 Symbol actual_edges=E(A(image,U(len,R(c)),A(upair,AT(L(R(labels)),AT(L(R(c)),B)),AT(L(R(labels)),AT(L(R(edge)),AT(L(R(c)),B))))));
 Symbol given_edges=E(A(image,U(range,R(given)),A(upair,P0(B),P1(B))));
 (void)iu;
 return E(AND(U(valid,U(map,R(X))),AND(A(emb,U(map,R(X)),R(ring)),AND(A(contract,PAIR(U(map,R(X)),R(ring)),R(c)),AND(EQ(U(graph,R(X)),R(dual)),AND(EQ(R(mapped_ring),R(rl)),EQ(R(actual_edges),R(given_edges))))))));
}
#define FOLD(name,row,mode) static Symbol name(DefinitionState*s){return fold(s,row,mode);}
static Symbol fold(DefinitionState*s,unsigned row,bool count) {
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row),succ=require_natural_successor(s);
 const DefinitionExpr *test=A(r,P0(B),L(R(Y))),*acc=P1(B);
 return E(A(rec,PAIR(count?ZERO:ONE,R(X)),count?ITE(test,U(succ,acc),acc):AND(acc,test)));
}
FOLD(count_all,SC_COUNT_ROW,true) FOLD(inter_all,SC_INTER_ROW,true)
FOLD(cycle_all,SC_CYCLE_ROW,false) FOLD(dart_all,SC_DART_ROW,false)
FOLD(node_count,SC_NODE_HEAD_ROW,true) FOLD(face_count,SC_FACE_HEAD_ROW,true) FOLD(edge_count,SC_EDGE_HEAD_ROW,true)
FOLD(ring_all,SC_RING_ROW,false) FOLD(contract_all,SC_CONTRACT_ROW,false) FOLD(end_all,SC_END_ROW,false)
FOLD(incidence_count,SC_INCIDENCE_ROW,true) FOLD(nonadj_all,SC_NONADJ_ROW,false)
FOLD(bound_all,SC_BOUND_ROW,false)
FOLD(adj_count,SC_ADJ_ROW,true) FOLD(pair_all,SC_PAIR_ROW,false) FOLD(vertex_all,SC_VERTEX_ROW,false)
/* Total occurrence count. The prefix counter remains available for folds. */
static Symbol list_count_body(DefinitionState*s) {
 Operations o=operations(s);Symbol count=G(SC_COUNT),len=require_list_length(s);
 return E(A(count,LEN(R(X)),PAIR(R(X),R(Y))));
}
static const DefinitionRecipe recipes[]={
#define D(n,a,b) {"definition.fourcolor.structure." n ".v1",n,a,0,b,NULL}
 D("structureAt",2,at_body),D("structureLt",2,lt_body),D("structureAdd",2,add_body),
 D("structureCountRow",2,count_row),D("structureCount",2,count_all),D("structureIntersectionRow",2,inter_row),D("structureIntersection",2,inter_all),
 D("structureCycleRow",2,cycle_row),D("structureCycleAll",2,cycle_all),D("structureCycle",2,cycle_body),
 D("structureDartRow",2,dart_row),D("structureDarts",2,dart_all),D("structureNodeHeadRow",2,node_head_row),D("structureNodeCount",2,node_count),D("structureFaceHeadRow",2,face_head_row),D("structureFaceCount",2,face_count),D("structureEdgeHeadRow",2,edge_head_row),D("structureEdgeCount",2,edge_count),D("structureRingRow",2,ring_row),D("structureRingAll",2,ring_all),D("structureContractRow",2,contract_row),D("structureContractAll",2,contract_all),D("structureEndRow",2,end_row),D("structureEndAll",2,end_all),D("structureIncidenceRow",2,incidence_row),D("structureIncidenceCount",2,incidence_count),D("structureNonadjacentRow",2,nonadj_row),D("structureNonadjacentAll",2,nonadj_all),D("structureAdjacentRow",2,adj_row),D("structureAdjacentCount",2,adj_count),D("structurePairRow",2,pair_row),D("structurePairs",2,pair_all),D("structureVertexRow",2,vertex_row),D("structureVertices",2,vertex_all),D("structureBoundRow",2,bound_row),D("structureBoundAll",2,bound_all),D("structureSubtract",2,sub_body),D("structureCheck",1,check_body),D("structureMap",1,map_body),D("structureGraph",1,graph_body),D("structureConclusion",1,conclusion),D("structureListCount",2,list_count_body)
};
const char *four_color_structure_name(unsigned i){definitions_require(i<SC_OPS,"structure operation index");return recipes[i].name;}
Symbol four_color_structure_require(DefinitionState*s,unsigned i){definitions_require(i<SC_OPS,"structure operation index");return definition_require(s,&recipes[i]);}
bool four_color_structure_fold(unsigned op,unsigned *row,bool *count) {
 static const unsigned folds[][3]={{SC_BOUND_ALL,SC_BOUND_ROW,0},{SC_COUNT,SC_COUNT_ROW,1},{SC_INTER,SC_INTER_ROW,1},{SC_CYCLE_ALL,SC_CYCLE_ROW,0},{SC_DART_ALL,SC_DART_ROW,0},{SC_NODE_HEAD_COUNT,SC_NODE_HEAD_ROW,1},{SC_FACE_HEAD_COUNT,SC_FACE_HEAD_ROW,1},{SC_EDGE_HEAD_COUNT,SC_EDGE_HEAD_ROW,1},{SC_RING_ALL,SC_RING_ROW,0},{SC_CONTRACT_ALL,SC_CONTRACT_ROW,0},{SC_END_ALL,SC_END_ROW,0},{SC_INCIDENCE_COUNT,SC_INCIDENCE_ROW,1},{SC_NONADJ_ALL,SC_NONADJ_ROW,0},{SC_ADJ_COUNT,SC_ADJ_ROW,1},{SC_PAIR_ALL,SC_PAIR_ROW,0},{SC_VERTEX_ALL,SC_VERTEX_ROW,0}};
 for(unsigned i=0;i<sizeof(folds)/sizeof(*folds);++i)if(op==folds[i][0]){*row=folds[i][1];*count=folds[i][2];return true;}
 return false;
}

/* Sparse incidence checking. These definitions contain no assumptions.
 * Every lookup used as a witness has an explicit bound, including zero. */
#define S(i) four_color_sparse_structure_require(s,i)
static Symbol sparse_fold(DefinitionState*s,unsigned row) {
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=S(row);
 return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));
}
static Symbol sparse_vertices(DefinitionState*s){return sparse_fold(s,SS_VERTEX_ROW);}
static Symbol sparse_base(DefinitionState*s){return check_core(s,S(SS_VERTEX_ALL),G(SC_DART_ALL),false);}
/* X = neighbor position; Y = (source,W). */
static Symbol sparse_neighbor_row(DefinitionState*s) {
 Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s);
 Symbol d=E(P0(P1(R(Y)))),u=E(P0(R(Y))),w=E(P0(P1(P1(R(Y)))));
 Symbol edge=field(s,d,SC_EDGE),labels=field(s,d,SC_LABEL),ns=field(s,d,SC_NEIGHBORS);
 const DefinitionExpr *dart=AT(AT(R(w),R(u)),R(X)),*target=AT(AT(R(ns),R(u)),R(X));
 return E(AND(LESS(dart,LEN(R(edge))),AND(EQ(AT(R(labels),dart),R(u)),EQ(AT(R(labels),AT(R(edge),dart)),target))));
}
static Symbol sparse_neighbors(DefinitionState*s){return sparse_fold(s,SS_NEIGHBOR_ROW);}
/* X = source vertex; Y = W. Check witness lengths before using them. */
static Symbol sparse_source_row(DefinitionState*s) {
 Operations o=operations(s);Symbol at=G(SC_AT),len=require_list_length(s),rows=S(SS_NEIGHBOR_ALL);
 Symbol d=E(P0(R(Y))),ns=field(s,d,SC_NEIGHBORS);
 const DefinitionExpr *neighbors=AT(R(ns),R(X)),*witness=AT(P0(P1(R(Y))),R(X));
 return E(AND(EQ(LEN(witness),LEN(neighbors)),A(rows,LEN(neighbors),PAIR(R(X),R(Y)))));
}
static Symbol sparse_sources(DefinitionState*s){return sparse_fold(s,SS_SOURCE_ROW);}
/* X = dart; Y = W. Every dart's directed endpoint pair must occur. */
static Symbol sparse_dart_row(DefinitionState*s) {
 Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s);
 Symbol d=E(P0(R(Y))),edge=field(s,d,SC_EDGE),labels=field(s,d,SC_LABEL),ns=field(s,d,SC_NEIGHBORS);
 const DefinitionExpr *u=AT(R(labels),R(X)),*v=AT(R(labels),AT(R(edge),R(X))),
  *neighbors=AT(R(ns),u),*position=AT(P1(P1(R(Y))),R(X));
 return E(AND(LESS(position,LEN(neighbors)),EQ(AT(neighbors,position),v)));
}
static Symbol sparse_darts(DefinitionState*s){return sparse_fold(s,SS_DART_ROW);}
static Symbol sparse_check_core(DefinitionState*s,Symbol base) {
 Operations o=operations(s);Symbol len=require_list_length(s),sources=S(SS_SOURCE_ALL),darts=S(SS_DART_ALL);
 Symbol d=E(P0(R(X))),edge=field(s,d,SC_EDGE),reps=field(s,d,SC_REPS);
 return E(AND(U(base,R(d)),AND(EQ(LEN(P0(P1(R(X)))),LEN(R(reps))),
  AND(EQ(LEN(P1(P1(R(X)))),LEN(R(edge))),AND(A(sources,LEN(R(reps)),R(X)),A(darts,LEN(R(edge)),R(X)))))));
}
static Symbol sparse_check(DefinitionState*s){return sparse_check_core(s,S(SS_BASE));}
static const DefinitionRecipe sparse_recipes[]={
#define SD(n,a,b) {"definition.fourcolor.structure.sparse." n ".v1",n,a,0,b,NULL}
 SD("structureSparseVertexRow",2,sparse_vertex_row),SD("structureSparseVertices",2,sparse_vertices),
 SD("structureSparseBase",1,sparse_base),SD("structureSparseNeighborRow",2,sparse_neighbor_row),
 SD("structureSparseNeighbors",2,sparse_neighbors),SD("structureSparseSourceRow",2,sparse_source_row),
 SD("structureSparseSources",2,sparse_sources),SD("structureSparseDartRow",2,sparse_dart_row),
 SD("structureSparseDarts",2,sparse_darts),SD("structureSparseCheck",1,sparse_check)
};
Symbol four_color_sparse_structure_require(DefinitionState*s,unsigned i){definitions_require(i<SS_OPS,"sparse structure index");return definition_require(s,&sparse_recipes[i]);}
bool four_color_sparse_structure_fold(unsigned i,unsigned*row){
 switch(i){case SS_VERTEX_ALL:*row=SS_VERTEX_ROW;return true;case SS_NEIGHBOR_ALL:*row=SS_NEIGHBOR_ROW;return true;
 case SS_SOURCE_ALL:*row=SS_SOURCE_ROW;return true;case SS_DART_ALL:*row=SS_DART_ROW;return true;default:return false;}
}

/* Position certificates prove a complete cycle partition using one local
 * transition per dart. No orbit-membership or distinctness search. */
#define O(i) four_color_orbit_structure_require(s,i)
static Symbol orbit_fold(DefinitionState*s,unsigned row) {
 Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=O(row);
 return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));
}
static Symbol orbit_row(DefinitionState*s) {
 Operations o=operations(s);Symbol at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s),succ=require_natural_successor(s);
 const DefinitionExpr *perm=P0(R(Y)),*table=P0(P1(R(Y))),*positions=P1(P1(R(Y))),
  *next=AT(perm,R(X)),*cycle=AT(table,R(X)),*pos=AT(positions,R(X)),
  *successor=ITE(EQ(SU(pos),LEN(cycle)),ZERO,SU(pos));
 return E(AND(LESS(next,LEN(perm)),AND(LESS(pos,LEN(cycle)),AND(EQ(AT(cycle,pos),R(X)),
  AND(EQ(AT(table,next),cycle),EQ(AT(positions,next),successor))))));
}
static Symbol orbit_position(DefinitionState*s) {
 Operations o=operations(s);Symbol lt=G(SC_LT),succ=require_natural_successor(s);
 const DefinitionExpr *k=P0(R(X)),*next=P1(R(X)),*successor=ITE(EQ(SU(k),R(Y)),ZERO,SU(k));
 return E(AND(LESS(k,R(Y)),EQ(next,successor)));
}
static Symbol orbit_position_require(DefinitionState*s) {
 static const DefinitionRecipe recipe={"definition.fourcolor.structure.orbitPosition.v1","structureOrbitPosition",2,0,orbit_position,NULL};
 return definition_require(s,&recipe);
}
static Symbol orbit_position_row(DefinitionState*s) {
 Operations o=operations(s);Symbol position=orbit_position_require(s);
 return E(AND(A(position,P0(R(X)),P1(R(X))),AND(P0(R(Y)),AND(P0(P1(R(Y))),P1(P1(R(Y)))))));
}
Symbol four_color_orbit_position_application(DefinitionState*s) {
 static const DefinitionRecipe recipe={"definition.fourcolor.structure.orbitPositionRow.v1","structureOrbitPositionRow",2,0,orbit_position_row,NULL};
 Operations o=operations(s);Symbol row=definition_require(s,&recipe),at=G(SC_AT),lt=G(SC_LT),len=require_list_length(s);
 const DefinitionExpr *perm=P0(R(Y)),*table=P0(P1(R(Y))),*positions=P1(P1(R(Y))),
  *next=AT(perm,R(X)),*cycle=AT(table,R(X)),*pos=AT(positions,R(X));
 return E(A(row,PAIR(PAIR(pos,AT(positions,next)),LEN(cycle)),
  PAIR(LESS(next,LEN(perm)),PAIR(EQ(AT(cycle,pos),R(X)),EQ(AT(table,next),cycle)))));
}
static Symbol orbit_all(DefinitionState*s){return orbit_fold(s,OC_ROW);}
static Symbol orbit_table_check(DefinitionState*s) {
 Operations o=operations(s);Symbol len=require_list_length(s),all=O(OC_ALL);
 const DefinitionExpr *n=LEN(P0(R(X)));
 return E(AND(EQ(LEN(P0(P1(R(X)))),n),AND(EQ(LEN(P1(P1(R(X)))),n),A(all,n,R(X)))));
}
static Symbol indexed_darts(DefinitionState*s){return orbit_fold(s,OC_DART_ROW);}
static Symbol indexed_base(DefinitionState*s){return check_core(s,S(SS_VERTEX_ALL),O(OC_DART_ALL),false);}
static Symbol indexed_sparse(DefinitionState*s){return sparse_check_core(s,O(OC_BASE));}
static Symbol indexed_check_core(DefinitionState*s,bool cardinal_euler) {
 Operations o=operations(s);Symbol check=O(OC_TABLE_CHECK);
 Symbol base=cardinal_euler?four_color_cardinality_structure_require(s,CE_SPARSE_CHECK):O(OC_SPARSE_CHECK);
 Symbol d=E(P0(P0(R(X)))),node=field(s,d,SC_NODE),face=field(s,d,SC_FACE),
  no=field(s,d,SC_NODE_ORBITS),fo=field(s,d,SC_FACE_ORBITS);
 const DefinitionExpr *np=P0(P1(R(X))),*fp=P1(P1(R(X)));
 return E(AND(U(base,P0(R(X))),AND(U(check,PAIR(R(node),PAIR(R(no),np))),
  U(check,PAIR(R(face),PAIR(R(fo),fp))))));
}
static Symbol indexed_check(DefinitionState*s){return indexed_check_core(s,false);}
static const DefinitionRecipe orbit_recipes[]={
#define OD(n,a,b) {"definition.fourcolor.structure.orbits." n ".v1",n,a,0,b,NULL}
 OD("structureOrbitRow",2,orbit_row),OD("structureOrbitAll",2,orbit_all),
 OD("structureOrbitTableCheck",1,orbit_table_check),OD("structureIndexedDartRow",2,indexed_dart_row),
 OD("structureIndexedDarts",2,indexed_darts),OD("structureIndexedBase",1,indexed_base),
 OD("structureIndexedSparse",1,indexed_sparse),OD("structureIndexedCheck",1,indexed_check)
};
Symbol four_color_orbit_structure_require(DefinitionState*s,unsigned i){definitions_require(i<OC_OPS,"orbit structure index");return definition_require(s,&orbit_recipes[i]);}
bool four_color_orbit_structure_fold(unsigned i,unsigned*row){
 switch(i){case OC_ALL:*row=OC_ROW;return true;case OC_DART_ALL:*row=OC_DART_ROW;return true;default:return false;}
}
static Symbol cardinal_base(DefinitionState*s){
 Symbol vertices=S(SS_VERTEX_ALL),darts=O(OC_DART_ALL);
 return check_core(s,vertices,darts,true);
}
static Symbol cardinal_sparse(DefinitionState*s){return sparse_check_core(s,four_color_cardinality_structure_require(s,CE_BASE));}
static Symbol cardinal_check(DefinitionState*s){return indexed_check_core(s,true);}
Symbol four_color_cardinality_structure_require(DefinitionState*s,unsigned i){
 static const DefinitionRecipe recipes[]={
  {"definition.fourcolor.structure.cardinality.base.v1","structureCardinalityBase",1,0,cardinal_base,NULL},
  {"definition.fourcolor.structure.cardinality.sparse.v1","structureCardinalitySparse",1,0,cardinal_sparse,NULL},
  {"definition.fourcolor.structure.cardinality.check.v1","structureCardinalityCheck",1,0,cardinal_check,NULL}};
 definitions_require(i<CE_OPS,"cardinality structure index");return definition_require(s,&recipes[i]);
}
