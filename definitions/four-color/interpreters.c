#include "internal.h"
#include "interpreters.h"

static Symbol bit_at(DefinitionState *s) {
  Operations o=operations(s);
  Symbol rec=require_natural_recursion(s),len=require_list_length(s),
    norm=require_to_list(s),at=require_graph_apply(s);
  return E(A(rec,PAIR(R(Y),U(len,R(X))),
    ITE(EQ(A(at,L(U(norm,R(X))),P0(B)),ONE),P1(P1(B)),P0(P1(B)))));
}
GET(require_diagram_bit_at,"diagramBitAt",2,bit_at)

static Symbol color_test(DefinitionState *s,unsigned c) {
  Operations o=operations(s);Symbol at=require_diagram_bit_at(s);
  const DefinitionExpr *lo=A(at,V0,R(Y)),*hi=A(at,V1,R(Y));
  return E(AND(c&1?lo:NOT(lo),c&2?hi:NOT(hi)));
}
#define COLOR(c) \
static Symbol color_##c(DefinitionState*s){return color_test(s,c);} \
static GET(require_color_##c,"diagramColor" #c,2,color_##c)
COLOR(0) COLOR(1) COLOR(2) COLOR(3)
Symbol require_diagram_color_test(DefinitionState*s,unsigned c) {
  definitions_require(c<4,"diagram color 0..3");
  Symbol(*const get[])(DefinitionState*)={require_color_0,require_color_1,require_color_2,require_color_3};
  return get[c](s);
}
static Symbol edge(DefinitionState*s) {
  Operations o=operations(s);Symbol at=require_diagram_bit_at(s);
  const DefinitionExpr *a=A(at,P0(V0),R(Y)),*b=A(at,P0(V1),R(Y)),
    *c=A(at,P1(V0),R(Y)),*d=A(at,P1(V1),R(Y));
  return E(NOT(AND(OR(AND(a,b),AND(NOT(a),NOT(b))),
                      OR(AND(c,d),AND(NOT(c),NOT(d))))));
}
GET(require_diagram_edge_check,"diagramEdgeCheck",2,edge)

/* Fold over listLength(X); non-lists have length zero. Boolean accumulation
 * preserves unrounded algebra values, unlike quantified truth evaluation. */
static Symbol fold(DefinitionState*s,Symbol item,bool conjunction) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),
    len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s);
  return E(A(rec,PAIR(conjunction?ONE:ZERO,U(len,R(X))),
    A(conjunction?o.and:o.or,P1(B),A(item,A(at,L(U(norm,R(X))),P0(B)),L(R(Y))))));
}
static Symbol checks(DefinitionState*s){Symbol item=require_diagram_edge_check(s);return fold(s,item,true);}
GET(require_diagram_interior_check,"diagramInteriorCheck",2,checks)
#define NEIGHBOR(c) \
static Symbol neighbors_##c(DefinitionState*s){Symbol item=require_diagram_color_test(s,c);return fold(s,item,false);} \
static GET(require_neighbors_##c,"diagramNeighborColor" #c,2,neighbors_##c)
NEIGHBOR(0) NEIGHBOR(1) NEIGHBOR(2) NEIGHBOR(3)
Symbol require_diagram_neighbor_color(DefinitionState*s,unsigned c) {
  definitions_require(c<4,"diagram neighbor color 0..3");
  Symbol(*const get[])(DefinitionState*)={require_neighbors_0,require_neighbors_1,require_neighbors_2,require_neighbors_3};
  return get[c](s);
}
static Symbol collision_row(DefinitionState*s) {
  Operations o=operations(s);Symbol result=o.zero;
  for(unsigned c=4;c-->0;) {
    Symbol has=require_diagram_neighbor_color(s,c),color=require_diagram_color_test(s,c);
    result=E(OR(AND(A(has,V1,P0(R(Y))),A(color,V0,P1(R(Y)))),R(result)));
  }
  return result;
}
static GET(require_collision_row,"diagramCollisionRow",2,collision_row)
static Symbol collision(DefinitionState*s){Symbol row=require_collision_row(s);return fold(s,row,false);}
GET(require_diagram_boundary_collision,"diagramBoundaryCollision",2,collision)

/* Boolean-semiring automaton. Four weights are stored as ((w0,w1),(w2,w3)).
 * State=(remaining trace,vector). A transition consumes exactly one row and
 * one trace letter; an empty/invalid trace makes every outgoing weight false.
 * No quantifier or choice is used to aggregate Boolean weights. */
static Symbol vector_entry(DefinitionState*s,Symbol v,unsigned c) {
  Operations o=operations(s);Symbol half=definition_unary(s,c<2?o.p0:o.p1,v);
  return definition_unary(s,c&1?o.p1:o.p0,half);
}
static Symbol scan_step(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),
    tail=require_list_tail(s),at=require_graph_apply(s),succ=require_successor(s);
  Symbol trace=E(P0(R(Y))),vec=E(P1(R(Y))),letter[3],result[4];
  letter[0]=o.one;letter[1]=definition_unary(s,succ,o.one);letter[2]=definition_unary(s,succ,letter[1]);
  Symbol head=E(A(at,U(norm,R(trace)),ZERO));
  Symbol nonempty=E(NOT(EQ(U(len,R(trace)),ZERO)));
  for(unsigned d=0;d<4;++d) {
    Symbol cases[3];
    for(unsigned e=1;e<4;++e) {
      Symbol w=vector_entry(s,X,d^e),v=vector_entry(s,vec,d^e);
      cases[e-1]=E(AND(AND(R(nonempty),EQ(R(head),R(letter[e-1]))),AND(R(w),R(v))));
    }
    result[d]=E(OR(R(cases[0]),OR(R(cases[1]),R(cases[2]))));
  }
  return E(PAIR(U(tail,R(trace)),PAIR(PAIR(R(result[0]),R(result[1])),PAIR(R(result[2]),R(result[3])))));
}
static GET(require_scan_step,"diagramWeightedStep",2,scan_step)
static Symbol weighted_scan(DefinitionState*s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),len=require_list_length(s),
    norm=require_to_list(s),at=require_graph_apply(s),step=require_scan_step(s);
  /* X=weight rows, Y=(trace,initial vector). */
  Symbol state=E(A(rec,PAIR(R(Y),U(len,R(X))),
    A(step,A(at,L(U(norm,R(X))),P0(B)),P1(B))));
  return E(AND(EQ(U(len,P0(R(state))),ZERO),P0(P0(P1(R(state))))));
}
static GET(require_weighted_scan,"diagramWeightedScan",2,weighted_scan)
static Symbol basis(DefinitionState*s,unsigned c) {
  Operations o=operations(s);
  return E(PAIR(PAIR(c==0?ONE:ZERO,c==1?ONE:ZERO),PAIR(c==2?ONE:ZERO,c==3?ONE:ZERO)));
}
static Symbol compatibility_weights(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),
    graph=require_function_graph(s),at=require_graph_apply(s);Symbol w[4];
  for(unsigned c=0;c<4;++c) {
    Symbol has=require_diagram_neighbor_color(s,c);
    w[c]=E(NOT(A(has,P1(A(at,L(U(norm,R(X))),B)),L(R(Y)))));
  }
  return E(A(graph,U(len,R(X)),PAIR(PAIR(R(w[0]),R(w[1])),PAIR(R(w[2]),R(w[3])))));
}
static GET(require_compatibility_weights,"diagramCompatibilityWeights",2,compatibility_weights)
static Symbol compatibility(DefinitionState*s,unsigned c) {
  Operations o=operations(s);Symbol weights=require_compatibility_weights(s),scan=require_weighted_scan(s),initial=basis(s,c);
  return E(A(scan,A(weights,R(X),P0(R(Y))),PAIR(P1(R(Y)),R(initial))));
}
#define COMPAT(c) \
static Symbol compatibility_##c(DefinitionState*s){return compatibility(s,c);} \
static GET(require_compatibility_##c,"diagramSeedCompatibility" #c,2,compatibility_##c)
COMPAT(0) COMPAT(1) COMPAT(2) COMPAT(3)
Symbol require_diagram_seed_compatibility(DefinitionState*s,unsigned c) {
  definitions_require(c<4,"compatibility initial color");
  Symbol(*const get[])(DefinitionState*)={require_compatibility_0,require_compatibility_1,require_compatibility_2,require_compatibility_3};return get[c](s);
}
/* All 24 palette-dependent observers share one generic definition. A palette
 * is a vector of four ordinal color values. Equality selects the corresponding
 * Boolean color predicate without rounding that predicate's value. */
static Symbol observer_weights(DefinitionState*s) {
  Operations o=operations(s);Symbol len=require_list_length(s),norm=require_to_list(s),
    graph=require_function_graph(s),at=require_graph_apply(s),succ=require_successor(s);
  Symbol vals[4]={o.zero,o.one,0,0};vals[2]=definition_unary(s,succ,o.one);vals[3]=definition_unary(s,succ,vals[2]);
  Symbol w[4];
  /* X=groups, Y=(palette vector,(boundary data,guard)). */
  for(unsigned c=0;c<4;++c) {
    Symbol pal=vector_entry(s,E(P0(R(Y))),c),sum=o.zero;
    for(unsigned k=4;k-->0;) {
      Symbol test=require_diagram_color_test(s,k);
      sum=E(OR(AND(EQ(L(R(pal)),R(vals[k])),A(test,P0(A(at,L(U(norm,R(X))),B)),L(P0(P1(R(Y)))))),R(sum)));
    }
    w[c]=E(AND(L(P1(P1(R(Y)))),R(sum)));
  }
  return E(A(graph,U(len,R(X)),PAIR(PAIR(R(w[0]),R(w[1])),PAIR(R(w[2]),R(w[3])))));
}
static GET(require_observer_weights,"diagramObservationWeights",2,observer_weights)
static Symbol observer(DefinitionState*s) {
  Operations o=operations(s);Symbol weights=require_observer_weights(s),scan=require_weighted_scan(s);
  /* X=groups, Y=((palette,initial vector),(boundary,(guard,trace))). */
  return E(A(scan,A(weights,R(X),PAIR(P0(P0(R(Y))),PAIR(P0(P1(R(Y))),P0(P1(P1(R(Y))))))),
    PAIR(P1(P1(P1(R(Y)))),P1(P0(R(Y))))));
}
static GET(require_observer,"diagramObservation",2,observer)
Symbol require_diagram_observation(DefinitionState*s,unsigned pal,unsigned c) {
  definitions_require(pal<256&&c<4,"observation parameters");unsigned seen=0;
  Operations o=operations(s);Symbol succ=require_successor(s),values[4]={o.zero,o.one,0,0};
  values[2]=definition_unary(s,succ,o.one);values[3]=definition_unary(s,succ,values[2]);
  for(unsigned k=0;k<4;++k)seen|=1u<<((pal>>(2*k))&3);
  definitions_require(seen==15,"observation palette permutation");
  Symbol permutation=E(PAIR(PAIR(R(values[pal&3]),R(values[(pal>>2)&3])),PAIR(R(values[(pal>>4)&3]),R(values[(pal>>6)&3]))));
  Symbol initial=basis(s,c),op=require_observer(s);
  return E(A(op,R(X),PAIR(PAIR(R(permutation),R(initial)),R(Y))));
}
static Symbol seed_row(DefinitionState*s) {
  Operations o=operations(s);Symbol check=require_diagram_interior_check(s),compat=require_diagram_seed_compatibility(s,0);
  return E(AND(A(check,P0(P0(R(Y))),R(X)),A(compat,P0(P1(P0(R(Y)))),PAIR(R(X),P1(P1(R(Y)))))));
}
static GET(require_seed_row,"diagramSeedRow",2,seed_row)
static Symbol seeds(DefinitionState*s){Symbol item=require_seed_row(s);return fold(s,item,false);}
GET(require_diagram_seed_evaluation,"diagramSeedEvaluation",2,seeds)
