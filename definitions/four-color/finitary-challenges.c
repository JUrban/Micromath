#include "contracts.h"
#include "bulk-tables.h"
#include "definitions/pairs.h"
#include "embedding.h"
#include "witnesses.h"
#include "decoded.h"
#include "color-constraints.h"
#include "color-bits.h"
#include "matching-code.h"
#include "masks.h"
#include "interpreters.h"
#include <string.h>
#include "internal.h"
static Symbol color_cases(DefinitionState*s) {
  Operations o=operations(s);Symbol color=require_to_four_color(s),d[4];
  for(unsigned k=0;k<4;++k)d[k]=four_color_digit(s,k);
  const DefinitionExpr *v=U(color,R(X));
  return E(OR(OR(EQ(v,R(d[0])),EQ(v,R(d[1]))),OR(EQ(v,R(d[2])),EQ(v,R(d[3])))));
}
static Symbol color_distinct(DefinitionState*s) {
  Operations o=operations(s);Symbol result=o.one,d[4];
  for(unsigned k=0;k<4;++k)d[k]=four_color_digit(s,k);
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j)result=E(AND(R(result),NOT(EQ(R(d[i]),R(d[j])))));
  return result;
}
static Symbol color_codec(DefinitionState*s,unsigned k) {
  Operations o=operations(s);Symbol low=require_color_low(s),high=require_color_high(s),round=definition_symbol(s,"ite.RoundBool"),color=require_to_four_color(s);
  const DefinitionExpr *a=U(round,U(low,R(X))),*b=U(round,U(high,R(X)));
  Symbol digit=four_color_digit(s,k);
  return E(EQ(AND(k&1?a:NOT(a),k&2?b:NOT(b)),EQ(U(color,R(X)),R(digit))));
}
#define CODEC(k) static Symbol color_codec_##k(DefinitionState*s){return color_codec(s,k);}
CODEC(0) CODEC(1) CODEC(2) CODEC(3)
#undef CODEC
static Symbol color_clauses(DefinitionState*s,bool contract) {
  Operations o=operations(s);Symbol color=require_to_four_color(s),rows[4];
  for(unsigned k=0;k<4;++k){
    Symbol a=four_color_atom(s,X,k),b=four_color_atom(s,Y,k);
    rows[k]=contract?E(AND(OR(NOT(R(a)),R(b)),OR(R(a),NOT(R(b))))):E(OR(NOT(R(a)),NOT(R(b))));
  }
  const DefinitionExpr *e=EQ(U(color,R(X)),U(color,R(Y)));
  return E(IMP(contract?e:NOT(e),AND(AND(R(rows[0]),R(rows[1])),AND(R(rows[2]),R(rows[3])))));
}
static Symbol color_edge_clauses(DefinitionState*s){return color_clauses(s,false);}
static Symbol color_contract_clauses(DefinitionState*s){return color_clauses(s,true);}
static Symbol graph_contract_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol col=require_graph_contract_coloring(s),at=require_graph_apply(s),color=require_to_four_color(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *f=P0(R(Y)),*u=P0(P1(R(Y))),*v=P1(P1(R(Y))),*edge=A(upair,u,v);
  return E(IMP(AND(A(col,R(X),f),IN(edge,P1(V0))),
    EQ(EQ(U(color,A(at,f,u)),U(color,A(at,f,v))),IN(edge,V1))));
}
static Symbol palette_prefix_rule(DefinitionState *s) {
  Operations o=operations(s);Symbol normal=require_palette_normal(s),prefix=require_palette_prefix(s),length=require_list_length(s);
  return E(IMP(AND(A(normal,V0,R(Y)),IN(V1,U(length,V0))),A(prefix,R(X),R(Y))));
}
static Symbol candidate_contract(DefinitionState *s) {
  Operations o=operations(s);Symbol candidate=require_diagram_color_candidate(s),contract=require_graph_contract_coloring(s),graph=require_diagram_code_graph(s);
  return E(IMP(A(candidate,R(X),R(Y)),A(contract,PAIR(U(graph,V0),P0(V1)),R(Y))));
}
static Symbol minimal_noncolorable(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_map_minimal_counterexample(s),c=require_map_colorable(s);
  return E(IMP(U(m,R(X)),NOT(U(c,R(X)))));
}
static Symbol minimal_eligible(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_map_minimal_counterexample(s),e=require_map_eligible(s);
  return E(IMP(U(m,R(X)),U(e,R(X))));
}
static Symbol map_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_to_finite_map(s),v=require_is_finite_map(s);
  return E(IMP(U(v,R(X)),EQ(U(m,R(X)),R(X))));
}
static Symbol word_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_to_color_word(s),v=require_is_color_word(s);
  return E(IMP(U(v,R(X)),EQ(U(m,R(X)),R(X))));
}
static Symbol color_identity(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_to_four_color(s),four=require_four_colors(s);
  return E(IMP(IN(R(X),R(four)),EQ(U(m,R(X)),R(X))));
}
static Symbol word_idempotent(DefinitionState *s) {
  Operations o=operations(s);Symbol n=require_to_color_word(s);
  return E(EQ(U(n,U(n,R(X))),U(n,R(X))));
}
static Symbol trace_idempotent(DefinitionState *s) {
  Operations o=operations(s);Symbol n=require_to_trace(s);
  return E(EQ(U(n,U(n,R(X))),U(n,R(X))));
}
static Symbol seed_good(DefinitionState *s) {
  Operations o=operations(s);Symbol e=require_diagram_extends(s),g=require_diagram_good(s);
  return E(IMP(A(e,R(X),R(Y)),A(g,R(X),R(Y))));
}
static Symbol matching_involution(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),n=require_to_nat(s),at=require_graph_apply(s);
  return E(IMP(A(m,R(X),R(Y)),AI(IN(B,L(U(n,R(X)))),EQ(A(at,L(R(Y)),A(at,L(R(Y)),B)),B))));
}
/* X=(length,family), Y=(trace,(direction,mask family)). */
static Symbol cover_hit(DefinitionState *s) {
  Operations o=operations(s);
  Symbol closed=require_kempe_closed(s),nz=require_nonzero_colors(s),
    cover=require_matching_cover(s),active=require_trace_active(s),
    card=require_nat_cardinality(s),flip=require_trace_flip(s);
  const DefinitionExpr *t=P0(R(Y)),*d=P0(P1(R(Y))),*masks=P1(P1(R(Y)));
  const DefinitionExpr *covered=A(cover,U(card,A(active,t,d)),masks);
  return E(IMP(AND(A(closed,V0,V1),AND(IN(t,V1),AND(IN(d,R(nz)),covered))),
    EA(IN(B,L(masks)),IN(A(flip,L(t),PAIR(L(d),B)),L(V1)))));
}
/* X=diagram, Y=(trace,(direction,mask family)). GoodAtTrace is the raw
 * semantic predicate: validity is explicit, and no flip is silently clamped. */
static Symbol cover_good(DefinitionState *s) {
  Operations o=operations(s);
  Symbol good=require_diagram_good(s),raw=require_diagram_good_at_trace(s),
    normalize=require_to_trace(s),space=require_trace_space(s),len=require_list_length(s),
    nz=require_nonzero_colors(s),cover=require_matching_cover(s),
    card=require_nat_cardinality(s),active=require_trace_active(s),flip=require_trace_flip(s);
  const DefinitionExpr *input=P0(R(Y)),*t=U(normalize,input),
    *d=P0(P1(R(Y))),*masks=P1(P1(R(Y)));
  const DefinitionExpr *predecessors=AI(IN(B,L(masks)),
    A(raw,L(R(X)),A(flip,L(t),PAIR(L(d),B))));
  return E(IMP(AND(IN(t,U(space,U(len,V1))),AND(IN(d,R(nz)),
    AND(A(cover,U(card,A(active,t,d)),masks),predecessors))),A(good,R(X),input)));
}
/* X=(port count,matching), Y=selected port set. Closure is only required
 * on the actual carrier; bits outside the carrier have no effect. */
static Symbol matching_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    select=require_matching_selection(s),n=require_to_nat(s),at=require_graph_apply(s);
  const DefinitionExpr *forward=AI(AND(IN(B,L(U(n,V0))),IN(B,L(R(Y)))),
    IN(A(at,L(V1),B),L(R(Y))));
  return E(IMP(AND(A(m,V0,V1),forward),A(select,V1,R(Y))));
}
/* X=(port count,matching), Y=left endpoint. The open chord interval uses
 * original port indices, exactly as the finite Catalan compiler does. */
static Symbol matching_chord(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    selected=require_matching_selection(s),n=require_to_nat(s),at=require_graph_apply(s),select=require_select(s);
  const DefinitionExpr *mate=A(at,V1,R(Y));
  const DefinitionExpr *inside=A(select,mate,IN(L(R(Y)),B));
  return E(IMP(AND(A(m,V0,V1),IN(R(Y),U(n,V0))),A(selected,V1,inside)));
}
static Symbol matching_complement(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    selected=require_matching_selection(s),n=require_to_nat(s),select=require_select(s);
  const DefinitionExpr *complement=A(select,U(n,V0),NOT(IN(B,L(R(Y)))));
  return E(IMP(A(m,V0,V1),EQ(A(selected,V1,R(Y)),A(selected,V1,complement))));
}
static Symbol matching_carrier(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    on=require_noncrossing_matching_on(s),n=require_to_nat(s);
  return E(EQ(A(m,R(X),R(Y)),A(on,U(n,R(X)),R(Y))));
}
/* X=(carrier,matching), Y=mask. No subset condition on the mask. */
static Symbol matching_restriction(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),
    selection=require_matching_selection(s),meet=require_intersection(s),restrict_op=require_graph_restrict(s);
  return E(IMP(AND(A(on,V0,V1),A(selection,V1,R(Y))),
    A(on,A(meet,V0,R(Y)),A(restrict_op,V1,R(Y)))));
}
static Symbol matching_chord_restriction(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),
    on=require_noncrossing_matching_on(s),n=require_to_nat(s),at=require_graph_apply(s),
    select=require_select(s),restrict_op=require_graph_restrict(s),meet=require_intersection(s);
  const DefinitionExpr *inside=A(select,A(at,V1,R(Y)),IN(L(R(Y)),B));
  return E(IMP(AND(A(m,V0,V1),IN(R(Y),U(n,V0))),
    A(on,A(meet,U(n,V0),inside),A(restrict_op,V1,inside))));
}
static Symbol matching_even(DefinitionState *s) {
  Operations o=operations(s);Symbol on=require_noncrossing_matching_on(s),
    finite=require_finite(s),parity=require_set_parity(s),zero=definition_symbol(s,"bool.False");
  return E(IMP(AND(U(finite,R(X)),A(on,R(X),R(Y))),EQ(U(parity,R(X)),R(zero))));
}
/* X=m, Y=(S,T): invariance commutes with union, without any matching premise. */
static Symbol matching_selection_union(DefinitionState *s) {
  Operations o=operations(s);Symbol selected=require_matching_selection(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(A(selected,R(X),P0(R(Y))),A(selected,R(X),P1(R(Y)))),
    A(selected,R(X),A(join,P0(R(Y)),P1(R(Y))))));
}
static Symbol matching_edge_selection(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),selected=require_matching_selection(s),
    n=require_to_nat(s),at=require_graph_apply(s),upair=definition_symbol(s,"set.Upair");
  return E(IMP(AND(A(m,V0,V1),IN(R(Y),U(n,V0))),A(selected,V1,A(upair,R(Y),A(at,V1,R(Y))))));
}
/* Original port labels are retained on both sides of the first chord. */
static Symbol matching_first_split(DefinitionState *s) {
  Operations o=operations(s);Symbol m=require_noncrossing_matching(s),on=require_noncrossing_matching_on(s),
    n=require_to_nat(s),at=require_graph_apply(s),select=require_select(s),next=require_successor(s),
    restrict_op=require_graph_restrict(s),parity=require_natural_parity(s);
  const DefinitionExpr *j=A(at,V1,ZERO),*carrier=U(n,V0);
  const DefinitionExpr *inside=A(select,j,IN(ZERO,B));
  const DefinitionExpr *outside=A(select,carrier,NOT(IN(B,L(U(next,j)))));
  return E(IMP(AND(A(m,V0,V1),IN(ZERO,carrier)),
    AND(AND(IN(j,carrier),EQ(U(parity,j),ONE)),
      AND(A(on,inside,A(restrict_op,V1,inside)),A(on,outside,A(restrict_op,V1,outside))))));
}
static Symbol edge_irreflexive(DefinitionState*s) {
  Operations o=operations(s);Symbol edge=require_diagram_edge_check(s);
  return E(EQ(A(edge,PAIR(R(X),R(X)),R(Y)),ZERO));
}
static Symbol colors_partition(DefinitionState*s) {
  Operations o=operations(s);Symbol a[4];
  for(unsigned c=0;c<4;++c)a[c]=require_diagram_color_test(s,c);
  return E(OR(R(a[0]),OR(R(a[1]),OR(R(a[2]),R(a[3])))));
}
static Symbol path_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_bit_at(s);return E(EQ(A(op,ZERO,R(Y)),R(Y)));
}
static Symbol seeds_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_seed_evaluation(s);return E(EQ(A(op,ZERO,R(Y)),ZERO));
}
static Symbol interior_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_diagram_interior_check(s);return E(EQ(A(op,ZERO,R(Y)),ONE));
}
static Symbol code_append_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_append(s);return E(EQ(A(op,ZERO,R(Y)),R(Y)));
}
static Symbol code_head_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_code_head(s);return E(EQ(U(op,ZERO),ZERO));
}
static Symbol partners_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_matching_partners(s);return E(EQ(A(op,R(X),PAIR(ZERO,R(Y))),ZERO));
}
static Symbol coverage_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_move_coverage(s);return E(EQ(A(op,R(X),PAIR(ZERO,R(Y))),ZERO));
}
static Symbol cover_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol op=require_color_move_cover(s),factor=require_color_matching_factor(s),ports=require_color_mask_ports(s);
  return E(EQ(A(op,R(X),PAIR(ZERO,R(Y))),NOT(U(factor,A(ports,R(X),PAIR(ZERO,R(Y)))))));
}
static Symbol predecessors_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol good=require_diagram_good_at_trace(s);
  Symbol view=E(A(good,R(X),P0(R(Y))));
  Symbol pred=define_color_move_predecessors(s,1,view);
  return E(EQ(A(pred,R(X),ZERO),ONE));
}
static Symbol decoded_graph(DefinitionState*s) {
  Operations o=operations(s);Symbol decode=require_diagram_decode(s),graph=require_diagram_code_graph(s);
  return E(EQ(P0(U(decode,R(X))),U(graph,R(X))));
}
static Symbol decoded_ring(DefinitionState*s) {
  Operations o=operations(s);Symbol decode=require_diagram_decode(s),ring=require_diagram_code_ring(s);
  return E(EQ(P1(U(decode,R(X))),U(ring,R(X))));
}
static Symbol bad_valid(DefinitionState*s) {
  Operations o=operations(s);Symbol bad=require_diagram_code_bad(s),valid=require_diagram_code_valid(s);
  return E(IMP(A(bad,R(X),R(Y)),U(valid,R(X))));
}
static Symbol invalid_good(DefinitionState*s) {
  Operations o=operations(s);Symbol good=require_diagram_code_good(s),valid=require_diagram_code_valid(s);
  return E(IMP(NOT(U(valid,R(X))),A(good,R(X),R(Y))));
}
static Symbol model_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol model=require_diagram_model_good(s),good=require_diagram_code_good(s);
  return E(EQ(A(model,PAIR(R(X),ZERO),R(Y)),A(good,R(X),R(Y))));
}
static Symbol matrix_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol matrix=require_color_matching_matrix(s);
  return E(EQ(A(matrix,ZERO,R(Y)),ZERO));
}
static Symbol witness_data(DefinitionState*s) {
  Operations o=operations(s);Symbol witness=require_diagram_matching_witness(s,1);
  return E(EQ(A(witness,R(X),R(Y)),A(witness,R(X),ZERO)));
}
static Symbol contract_off(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),off=require_map_contract_off_ring(s);
  return E(IMP(A(valid,R(X),R(Y)),A(off,R(X),R(Y))));
}
static Symbol contract_sparse(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),sparse=require_map_contract_sparse(s);
  return E(IMP(A(valid,R(X),R(Y)),A(sparse,V0,R(Y))));
}
static Symbol contract_size(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),size=require_contract_size(s);
  return E(IMP(A(valid,R(X),R(Y)),U(size,R(Y))));
}
static Symbol contract_triad(DefinitionState*s) {
  Operations o=operations(s);Symbol valid=require_map_valid_contract(s),len=require_list_length(s),four=require_four_colors(s),triad=require_map_contract_triad_exists(s);
  return E(IMP(A(valid,R(X),R(Y)),IMP(EQ(U(len,R(Y)),R(four)),A(triad,R(X),R(Y)))));
}
static Symbol contract_endpoints_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol ends=require_map_contract_darts(s);
  return E(EQ(A(ends,R(X),ZERO),ZERO));
}
static Symbol contract_size_empty(DefinitionState*s) {
  Operations o=operations(s);Symbol size=require_contract_size(s);
  return E(NOT(U(size,ZERO)));
}
static Symbol contract_face(DefinitionState*s) {
  Operations o=operations(s);Symbol col=require_map_contract_coloring(s),d=require_map_darts(s),face=require_map_face(s),at=require_graph_apply(s),color=require_to_four_color(s);
  return E(IMP(A(col,R(X),R(Y)),AI(IN(B,L(U(d,V0))),
    EQ(U(color,A(at,L(R(Y)),A(at,L(U(face,V0)),B))),U(color,A(at,L(R(Y)),B))))));
}
static Symbol kernel_apart(DefinitionState*s) {
  Symbol band=require_map_face_band(s),kernel=require_map_ring_kernel(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(A(disjoint,A(band,R(X),R(Y)),A(kernel,R(X),R(Y))));
}
/* Consumer fields stay folded: the structural certificate generator will
 * assemble these predicates, while occurrence transport can select them. */
#define EMB_FIELD(fn,get) \
static Symbol fn(DefinitionState*s) { \
 Operations o=operations(s);Symbol emb=require_map_embeddable(s),field=get(s); \
 return E(IMP(A(emb,R(X),R(Y)),A(field,R(X),R(Y)))); \
}
EMB_FIELD(embedding_geometry,require_map_patch_geometry)
EMB_FIELD(embedding_arities,require_map_ring_arities)
static Symbol embedding_radius(DefinitionState*s) {
 Operations o=operations(s);Symbol emb=require_map_embeddable(s),radius=require_map_radius_two(s),kernel=require_map_ring_kernel(s);
 return E(IMP(A(emb,R(X),R(Y)),A(radius,R(X),A(kernel,R(X),R(Y)))));
}
#define PRE_FIELD(fn,get) \
static Symbol fn(DefinitionState*s) { \
 Operations o=operations(s);Symbol pre=require_map_preembedding(s),field=get(s); \
 return E(IMP(A(pre,R(X),R(Y)),A(field,R(X),R(Y)))); \
}
PRE_FIELD(embedding_typed,require_map_preembedding_typed)
PRE_FIELD(embedding_faces,require_map_preembedding_faces)
PRE_FIELD(embedding_pre_arities,require_map_preembedding_arities)
PRE_FIELD(embedding_cover,require_map_preembedding_cover)
PRE_FIELD(embedding_connected,require_map_preembedding_connected)
static Symbol embedding_occurs_patch(DefinitionState*s) {
 Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),emb=require_map_embeddable(s);
 return E(IMP(A(occurs,R(X),R(Y)),A(emb,V0,V1)));
}
static Symbol embedding_occurs_pre(DefinitionState*s) {
 Operations o=operations(s);Symbol occurs=require_map_configuration_occurs(s),pre=require_map_preembedding(s),kernel=require_map_ring_kernel(s);
 return E(IMP(A(occurs,R(X),R(Y)),A(pre,PAIR(V0,PAIR(P0(R(Y)),A(kernel,V0,V1))),P1(R(Y)))));
}
/* X=(node,graph), Y=algebra. The domain condition suffices; no
 * transitivity of the graph's full domain is required. */
static Symbol bulk_readback_block(DefinitionState *s) {
 Operations o=operations(s);Symbol range=four_color_bulk_require(s,BT_RANGE),list=four_color_bulk_require(s,BT_LIST),
  read=four_color_bulk_require(s,BT_READ),values=four_color_bulk_require(s,BT_VALUES),len=require_list_length(s),cat=require_list_concat(s);
 const DefinitionExpr *r=U(range,R(X)),*pre=P0(R(Y)),*suf=P1(R(Y));
 return E(IMP(AND(U(definition_symbol(s,"ite.RoundBool"),P0(r)),EQ(U(len,pre),P0(P1(r)))),
  EQ(A(read,R(X),A(cat,pre,A(cat,U(list,R(X)),suf))),U(values,R(X)))));
}
static Symbol bulk_readback(DefinitionState *s) {
 Operations o=operations(s);Symbol list=four_color_bulk_require(s,BT_LIST),read=four_color_bulk_require(s,BT_READ),
  values=four_color_bulk_require(s,BT_VALUES),valid=four_color_bulk_require(s,BT_VALID);
 const DefinitionExpr *lhs=A(read,R(X),U(list,R(X)));
 return E(EQ(lhs,ITE(U(valid,R(X)),U(values,R(X)),lhs)));
}
static Symbol bulk_range_length(DefinitionState *s) {
 Operations o=operations(s);Symbol range=four_color_bulk_require(s,BT_RANGE),list=four_color_bulk_require(s,BT_LIST),
  len=require_list_length(s),add=require_integer_add(s);
 const DefinitionExpr *r=U(range,R(X));
 return E(IMP(U(definition_symbol(s,"ite.RoundBool"),P0(r)),EQ(P1(P1(r)),A(add,P0(P1(r)),U(len,U(list,R(X)))))));
}
static Symbol bulk_list_valid(DefinitionState *s) {
 Symbol list=four_color_bulk_require(s,BT_LIST),valid=require_is_list(s);
 return E(U(valid,U(list,R(X))));
}
static Symbol bulk_fold_default(DefinitionState *s) {
 Operations o=operations(s);Symbol fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),
  fork=four_color_bulk_require(s,BT_FORK),up=require_kuratowski_unpair(s),let=definition_symbol(s,"context.Let");
 const DefinitionExpr *payload=P1(U(up,R(X))),*children=U(up,payload);
 return E(IMP(AND(NOT(EQ(R(X),U(leaf,payload))),NOT(EQ(R(X),A(fork,P0(children),P1(children))))),
  EQ(A(fold,R(X),R(Y)),A(let,R(X),P0(R(Y))))));
}
static Symbol bulk_rule_fork(DefinitionState *s) {
 Operations o=operations(s);Symbol rule=four_color_bulk_rule_require(s),fork=four_color_bulk_require(s,BT_FORK),
  let=definition_symbol(s,"context.Let"),at=require_graph_apply(s);
 const DefinitionExpr *l=P0(V0),*r=P1(V0),*g=V1;
 return E(EQ(A(rule,PAIR(A(fork,l,r),g),R(Y)),A(let,PAIR(A(at,g,l),A(at,g,r)),P1(P1(R(Y))))));
}
static Symbol bulk_fold_fork(DefinitionState *s) {
 Operations o=operations(s);Symbol fold=four_color_bulk_fold_require(s),fork=four_color_bulk_require(s,BT_FORK),let=definition_symbol(s,"context.Let");
 return E(EQ(A(fold,A(fork,V0,V1),R(Y)),A(let,PAIR(A(fold,V0,R(Y)),A(fold,V1,R(Y))),P1(P1(R(Y))))));
}
static Symbol bulk_rule_leaf(DefinitionState *s) {
 Operations o=operations(s);Symbol rule=four_color_bulk_rule_require(s),leaf=four_color_bulk_require(s,BT_LEAF),let=definition_symbol(s,"context.Let");
 return E(EQ(A(rule,PAIR(U(leaf,V0),V1),R(Y)),A(let,V0,P0(P1(R(Y))))));
}
static Symbol bulk_fold_leaf(DefinitionState *s) {
 Operations o=operations(s);Symbol fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),let=definition_symbol(s,"context.Let");
 return E(EQ(A(fold,U(leaf,R(X)),R(Y)),A(let,R(X),P0(P1(R(Y))))));
}
static Symbol bulk_fold_agreement(DefinitionState *s) {
 Operations o=operations(s);Symbol predicate=four_color_bulk_predicate(s),fold=four_color_bulk_fold_require(s),
  tc=require_transitive_closure(s),single=definition_symbol(s,"set.Singleton"),at=require_graph_apply(s);
 return E(IMP(IN(V1,U(tc,U(single,V0))),
  EQ(A(at,CHOOSE(A(predicate,V0,R(Y))),V1),A(fold,V1,R(Y)))));
}
static Symbol bulk_fold_solution(DefinitionState *s) {
 Operations o=operations(s);Symbol predicate=four_color_bulk_predicate(s),rule=four_color_bulk_rule_require(s),
  solution=require_descendant_recursion_solution(s),keep=require_ctx_keep(s),
  comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
 Symbol body=E(A(rule,PAIR(P0(B),P1(B)),A(comp,R(Y),U(keep,R(tail)))));
 return E(A(solution,CHOOSE(R(predicate)),R(body)));
}
static Symbol bulk_fold_valuation(DefinitionState *s) {
 Symbol predicate=four_color_bulk_predicate(s),choose=definition_symbol(s,"quant.Choice"),let=definition_symbol(s,"context.Let");
 return E(A(let,U(choose,R(predicate)),R(predicate)));
}
static Symbol bulk_rule_locality(DefinitionState *s) {
 Operations o=operations(s);Symbol rule=four_color_bulk_rule_require(s),tc=require_transitive_closure(s),
   fun=require_function(s),dom=require_function_domain(s),restriction=require_graph_restrict(s);
 const DefinitionExpr *x=P0(R(X)),*g=P1(R(X)),*d=U(tc,x);
 return E(IMP(AND(U(fun,g),SUBSET(d,U(dom,g))),
   EQ(A(rule,R(X),R(Y)),A(rule,PAIR(x,A(restriction,g,d)),R(Y)))));
}
static const DefinitionChallenge catalogue[]={
#define CHALLENGE_V(n,desc,a,b,v) {n,desc,{"challenge.fourcolor.finite." n v,NULL,a,0,b,NULL}}
#define CHALLENGE(n,desc,a,b) CHALLENGE_V(n,desc,a,b,".v1")
#define CHALLENGE2(n,desc,a,b) CHALLENGE_V(n,desc,a,b,".v2")
 CHALLENGE("color-cases","A clamped color is one of the four ordinal colors",1,color_cases),
 CHALLENGE("color-distinct","The four ordinal colors are distinct",0,color_distinct),
 CHALLENGE("color-codec-0","Low/high bits characterize color zero",1,color_codec_0),
 CHALLENGE("color-codec-1","Low/high bits characterize color one",1,color_codec_1),
 CHALLENGE("color-codec-2","Low/high bits characterize color two",1,color_codec_2),
 CHALLENGE("color-codec-3","Low/high bits characterize color three",1,color_codec_3),
 CHALLENGE("color-edge-clauses","Different clamped colors supply all four edge clauses",2,color_edge_clauses),
 CHALLENGE("color-contract-clauses","Equal clamped colors supply all eight contraction clauses",2,color_contract_clauses),
 CHALLENGE("graph-contract-edge","An actual edge has equal colors exactly when contracted",2,graph_contract_edge),
 CHALLENGE("palette-normal-prefix","Palette order supplies each first-occurrence condition",2,palette_prefix_rule),
 CHALLENGE("diagram-candidate-contract","A semantic candidate supplies contracted graph coloring",2,candidate_contract),
 CHALLENGE("bulk-readback","Valid indexed trees read their values from their flattened lists",1,bulk_readback),
 CHALLENGE("bulk-readback-block","A valid tree reads its block inside any prefix and suffix",2,bulk_readback_block),
 CHALLENGE("bulk-range-length","A successful tree range has the length of its flattened list",1,bulk_range_length),
 CHALLENGE("bulk-list-valid","Bulk flattening always produces a list, including malformed nodes",1,bulk_list_valid),
 {"bulk-fold-default","Malformed nodes evaluate their default algebra body",{"challenge.fourcolor.finite.bulk-fold-default.v2",NULL,2,2,bulk_fold_default,NULL}},
 {"bulk-rule-fork","A fork row applies its joining algebra body",{"challenge.fourcolor.finite.bulk-rule-fork.v2",NULL,2,2,bulk_rule_fork,NULL}},
 {"bulk-fold-fork","The chosen fold evaluates a fork from its child folds",{"challenge.fourcolor.finite.bulk-fold-fork.v2",NULL,2,2,bulk_fold_fork,NULL}},
 {"bulk-fold-agreement","A chosen valuation agrees with the fold at every node in its domain",{"challenge.fourcolor.finite.bulk-fold-agreement.v2",NULL,2,2,bulk_fold_agreement,NULL}},
 {"bulk-fold-solution","The chosen valuation is a descendant-recursive solution",{"challenge.fourcolor.finite.bulk-fold-solution.v2",NULL,2,2,bulk_fold_solution,NULL}},
 {"bulk-rule-leaf","A leaf row applies the leaf algebra body",{"challenge.fourcolor.finite.bulk-rule-leaf.v2",NULL,2,2,bulk_rule_leaf,NULL}},
 {"bulk-fold-leaf","The chosen fold evaluates a leaf",{"challenge.fourcolor.finite.bulk-fold-leaf.v2",NULL,2,2,bulk_fold_leaf,NULL}},
 {"bulk-fold-valuation","The chosen bulk valuation satisfies every defining row",{"challenge.fourcolor.finite.bulk-fold-valuation.v2",NULL,2,2,bulk_fold_valuation,NULL}},
 {"bulk-rule-locality","Bulk evaluation reads only transitive descendants",{"challenge.fourcolor.finite.bulk-rule-locality.v2",NULL,2,2,bulk_rule_locality,NULL}},
 CHALLENGE("embedding-patch-geometry","Embeddable patches satisfy the geometric conditions",2,embedding_geometry),
 CHALLENGE("embedding-patch-arities","Embeddable patches have boundary face arities three to six",2,embedding_arities),
 CHALLENGE("embedding-patch-radius","Embeddable patch kernels have radius two",2,embedding_radius),
 CHALLENGE("embedding-pre-typed","Preembeddings map source darts into the target",2,embedding_typed),
 CHALLENGE("embedding-pre-faces","Preembeddings preserve faces on the region",2,embedding_faces),
 CHALLENGE("embedding-pre-arities","Preembeddings preserve face arities on the region",2,embedding_pre_arities),
 CHALLENGE("embedding-pre-cover","Preembedding central darts cover the region by faces",2,embedding_cover),
 CHALLENGE("embedding-pre-connected","Preembedding central darts satisfy restricted R-link connectivity",2,embedding_connected),
 CHALLENGE("embedding-occurs-patch","An occurrence supplies an embeddable patch",2,embedding_occurs_patch),
 CHALLENGE("embedding-occurs-pre","An occurrence supplies a preembedding of its kernel",2,embedding_occurs_pre),
 CHALLENGE("contract-kernel-disjoint-band","The ring kernel is disjoint from its boundary face band",2,kernel_apart),
 CHALLENGE2("contract-valid-off-ring","A valid contract avoids the ring",2,contract_off),
 CHALLENGE2("contract-valid-sparse","A valid contract is node-simple on its edge endpoints",2,contract_sparse),
 CHALLENGE2("contract-valid-size","A valid contract contains one to four edges",2,contract_size),
 CHALLENGE2("contract-valid-triad","A valid four-edge contract has a kernel triad",2,contract_triad),
 CHALLENGE("contract-endpoints-empty","The empty contract has no endpoints",1,contract_endpoints_empty),
 CHALLENGE("contract-size-empty","An empty contract is outside the valid size range",0,contract_size_empty),
 CHALLENGE("contract-coloring-face","Contract coloring preserves face colors",2,contract_face),
 CHALLENGE("diagram-matching-witness-data","The matching witness uses model/trace data only",2,witness_data),
 CHALLENGE("color-matching-matrix-empty","Zero ports produce empty chord data for every matching",2,matrix_empty),
 CHALLENGE("diagram-decode-graph","The decoded diagram exposes exactly its constructed graph",1,decoded_graph),
 CHALLENGE("diagram-decode-ring","The decoded diagram exposes exactly its boundary ring",1,decoded_ring),
 CHALLENGE("diagram-bad-valid","A computational bad boundary requires a valid code",2,bad_valid),
 CHALLENGE("diagram-invalid-good","Malformed codes are harmless in totalized goodness",2,invalid_good),
 CHALLENGE("diagram-model-empty","Without seeds model goodness is semantic code goodness",2,model_empty),
 CHALLENGE("color-predecessors-empty","An empty move family requires no predecessor goodness",1,predecessors_empty),
 CHALLENGE("color-matching-partners-empty","No remaining matching partner gives false",2,partners_empty),
 CHALLENGE("color-move-coverage-empty","No candidate moves give zero coverage",2,coverage_empty),
 CHALLENGE("color-move-cover-empty","An empty move cover holds exactly when no matching factor holds",2,cover_empty),
 CHALLENGE("color-code-append-empty","Code append preserves an arbitrary tail at empty input",2,code_append_empty),
 CHALLENGE("color-code-head-empty","An empty code list has zero head",0,code_head_empty),
 CHALLENGE("diagram-path-empty","An empty projection path preserves its input",2,path_empty),
 CHALLENGE("diagram-seeds-empty","No seed witness gives false",2,seeds_empty),
 CHALLENGE("diagram-interior-empty","No interior edge constraint gives true",2,interior_empty),
 CHALLENGE("diagram-edge-irreflexive","An encoded vertex does not differ from itself",2,edge_irreflexive),
 CHALLENGE("diagram-colors-partition","Four Boolean color cases exhaust arbitrary data",2,colors_partition),
 CHALLENGE("minimal-map-noncolorable","A minimal map counterexample is not colorable",1,minimal_noncolorable),
 CHALLENGE("minimal-map-eligible","A minimal map counterexample is eligible",1,minimal_eligible),
 CHALLENGE("to-finite-map-identity","Map normalization fixes valid finite maps",1,map_identity),
 CHALLENGE("to-color-word-identity","Word normalization fixes color words",1,word_identity),
 CHALLENGE("to-color-identity","Color normalization fixes the four colors",1,color_identity),
 CHALLENGE("to-color-word-idempotent","Color word normalization is idempotent",1,word_idempotent),
 CHALLENGE("to-trace-idempotent","Closed trace normalization is idempotent",1,trace_idempotent),
 CHALLENGE("diagram-extension-good","Direct extension implies finite Kempe goodness",2,seed_good),
 CHALLENGE("matching-involution","A noncrossing matching is an involution on its ports",2,matching_involution),
 CHALLENGE("kempe-cover-hit","A matching cover selects a flip remaining in a Kempe-closed family",2,cover_hit),
 CHALLENGE("diagram-cover-good","Good covered flips imply goodness of their source trace",2,cover_good),
 CHALLENGE("matching-selection-closure","Closure under a matching implies invariance of a selected set",2,matching_closure),
 CHALLENGE("matching-chord-selection","The open interior of a matching chord is a permitted selection",2,matching_chord),
 CHALLENGE("matching-selection-complement","A mask and its carrier complement select the same matchings",2,matching_complement),
 CHALLENGE("matching-carrier","Natural-port matchings agree with the carrier-level predicate",2,matching_carrier),
 CHALLENGE("matching-restriction","An invariant restriction remains a noncrossing matching",2,matching_restriction),
 CHALLENGE("matching-chord-restriction","Restrict a matching to the interior of a chord without relabeling",2,matching_chord_restriction),
 CHALLENGE("matching-even","A noncrossing matching on a finite carrier has even cardinality",2,matching_even),
 CHALLENGE("matching-selection-union","Unions of invariant masks are invariant",2,matching_selection_union),
 CHALLENGE("matching-edge-selection","The two endpoints of a matching edge are an invariant mask",2,matching_edge_selection),
 CHALLENGE("matching-first-split","The first chord has an odd partner and separates two restricted matchings",1,matching_first_split)
#undef CHALLENGE
};
const DefinitionChallenge *four_color_finitary_challenges(size_t *n){*n=sizeof(catalogue)/sizeof(*catalogue);return catalogue;}
const DefinitionChallenge *four_color_finitary_challenge(const char *name){size_t n;const DefinitionChallenge *c=four_color_finitary_challenges(&n);for(size_t i=0;i<n;i++)if(!strcmp(name,c[i].name))return c+i;return NULL;}
