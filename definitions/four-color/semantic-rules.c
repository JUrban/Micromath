/* Exact mathematical premises used by the native semantic bound compiler. */
#include "internal.h"
#include "semantic-rules.h"
#include "semantic-bound.h"
#include "source-bound.h"
#include "scalar-count.h"
#include "structure.h"

static Symbol upper_disjoint(DefinitionState *s,bool bounded) {
  Operations o=operations(s);
  Symbol upper=require_local_count_upper(s),cons=require_list_cons(s),len=require_list_length(s),
    lt=four_color_structure_require(s,SC_LT),apart=four_color_parts_require(s,PT_DISJOINT),
    read=bounded?four_color_structure_require(s,SC_AT):four_color_parts_require(s,PT_AT);
  const DefinitionExpr *entry=P0(R(Y)),*index=P1(R(Y));
  const DefinitionExpr *separated=A(apart,A(read,V0,index),A(read,entry,index));
  const DefinitionExpr *witness=bounded?AND(A(lt,index,U(len,V0)),
    AND(A(lt,index,U(len,entry)),separated)):separated;
  return E(IMP(witness,A(upper,R(X),PAIR(A(cons,entry,ZERO),ZERO))));
}
Symbol four_color_semantic_upper_disjoint_body(DefinitionState *s) {
  return upper_disjoint(s,false);
}
Symbol four_color_semantic_upper_disjoint_bounded_body(DefinitionState *s) {
  return upper_disjoint(s,true);
}
Symbol four_color_semantic_upper_excluded_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol upper=require_local_count_upper(s),cons=require_list_cons(s),len=require_list_length(s),
    lt=four_color_structure_require(s,SC_LT),at=four_color_structure_require(s,SC_AT);
  const DefinitionExpr *entry=P0(R(Y)),*index=P1(R(Y));
  return E(IMP(AND(A(lt,index,U(len,V1)),EQ(A(at,V1,index),entry)),
    A(upper,R(X),PAIR(A(cons,entry,ZERO),ZERO))));
}
Symbol four_color_semantic_lower_contained_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol lower=require_local_count_lower(s),cons=require_list_cons(s),len=require_list_length(s),
    lt=four_color_structure_require(s,SC_LT),sub=four_color_local_bound_require(s,LB_SUB),
    next=require_natural_successor(s);
  return E(IMP(AND(NOT(A(lt,U(len,V0),U(len,R(Y)))),A(sub,V0,R(Y))),
    A(lower,R(X),PAIR(A(cons,R(Y),ZERO),U(next,ZERO)))));
}

Symbol four_color_semantic_refine_transitive_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol refine=require_local_state_refines(s);
  const DefinitionExpr *start=R(X),*middle=P0(R(Y)),*end=P1(R(Y));
  return E(IMP(AND(A(refine,start,middle),A(refine,middle,end)),A(refine,start,end)));
}
static Symbol transfer(DefinitionState *s,Symbol bound) {
  Operations o=operations(s);
  Symbol refine=require_local_state_refines(s);
  const DefinitionExpr *state=P0(R(Y)),*limit=P1(R(Y));
  return E(IMP(AND(A(refine,R(X),state),A(bound,R(X),limit)),A(bound,state,limit)));
}
Symbol four_color_semantic_upper_refine_body(DefinitionState *s) {
  return transfer(s,require_local_count_upper(s));
}
Symbol four_color_semantic_lower_refine_body(DefinitionState *s) {
  return transfer(s,require_local_count_lower(s));
}
Symbol four_color_semantic_count_identity_body(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_local_count_equivalent(s),R(X),PAIR(R(Y),R(Y))));
}
Symbol four_color_semantic_count_refine_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol refine=require_local_state_refines(s),same=require_local_count_equivalent(s);
  const DefinitionExpr *list=P0(R(Y)),*old=P0(P1(R(Y))),*next=P1(P1(R(Y)));
  return E(IMP(AND(A(refine,V0,V1),AND(A(same,V0,PAIR(list,old)),A(same,V1,PAIR(old,next)))),
    A(same,V1,PAIR(list,next))));
}
Symbol four_color_semantic_upper_equivalent_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol same=require_local_count_equivalent(s),upper=require_local_count_upper(s);
  const DefinitionExpr *list=P0(R(Y)),*residual=P0(P1(R(Y))),*limit=P1(P1(R(Y)));
  return E(IMP(AND(A(same,R(X),PAIR(list,residual)),A(upper,R(X),PAIR(residual,limit))),
    A(upper,R(X),PAIR(list,limit))));
}

static Symbol fit_count_constructor(DefinitionState *s,bool concat) {
  Operations o=operations(s);
  Symbol count=require_local_pattern_count(s),fit=four_color_parts_require(s,PT_FIT),
    add=four_color_structure_require(s,SC_ADD),next=require_natural_successor(s);
  Symbol op=concat?require_list_concat(s):require_list_cons(s);
  const DefinitionExpr *tail=A(count,V1,R(Y));
  const DefinitionExpr *value=concat?A(add,A(count,V0,R(Y)),tail):
    ITE(A(fit,V0,R(Y)),U(next,tail),tail);
  return E(EQ(A(count,A(op,V0,V1),R(Y)),value));
}
Symbol four_color_local_fit_count_cons_body(DefinitionState *s) {
  return fit_count_constructor(s,false);
}
Symbol four_color_local_fit_count_concat_body(DefinitionState *s) {
  return fit_count_constructor(s,true);
}
Symbol four_color_local_fit_count_natural_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT),len=require_list_length(s);
  return E(U(require_natural(s),A(count,U(len,R(X)),PAIR(R(X),R(Y)))));
}

Symbol four_color_semantic_charge_refine_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol refine=require_local_state_refines(s),bound=require_local_data_bound(s);
  const DefinitionExpr *next=P0(R(Y)),*limits=P1(R(Y));
  return E(IMP(AND(A(refine,V1,next),A(bound,V0,PAIR(V1,limits))),
    A(bound,V0,PAIR(next,limits))));
}
static Symbol charge_arithmetic(DefinitionState *s,bool upper_only) {
  Operations o=operations(s);
  Symbol bound=require_local_data_bound(s),upper=require_local_count_upper(s),lower=require_local_count_lower(s);
  Symbol targets=four_color_local_bound_require(s,LB_TARGETS),sources=four_color_local_bound_require(s,LB_SOURCES);
  Symbol nat=require_to_nat(s),add=four_color_structure_require(s,SC_ADD),lt=four_color_structure_require(s,SC_LT);
  const DefinitionExpr *state=P0(V1),*limit=P1(V1),*pos=P0(limit),*neg=P1(limit);
  const DefinitionExpr *u=upper_only?R(Y):P0(R(Y)),*l=P1(R(Y));
  const DefinitionExpr *lhs=A(add,U(nat,u),neg),*rhs=upper_only?U(nat,pos):A(add,U(nat,l),pos);
  const DefinitionExpr *comparison=NOT(A(lt,rhs,lhs)),*checked_upper=A(upper,state,PAIR(U(targets,V0),u));
  const DefinitionExpr *guard=upper_only?AND(checked_upper,comparison):
    AND(checked_upper,AND(A(lower,state,PAIR(U(sources,V0),l)),comparison));
  return E(IMP(guard,A(bound,V0,V1)));
}
Symbol four_color_semantic_charge_arithmetic_body(DefinitionState *s) {
  return charge_arithmetic(s,false);
}
Symbol four_color_semantic_charge_upper_only_body(DefinitionState *s) {
  return charge_arithmetic(s,true);
}

static Symbol count_join(DefinitionState *s,bool upper,bool cons) {
  Operations o=operations(s);
  Symbol bound=upper?require_local_count_upper(s):require_local_count_lower(s);
  Symbol cat=require_list_concat(s),cell=require_list_cons(s),add=four_color_structure_require(s,SC_ADD),
    nat=require_to_nat(s);
  const DefinitionExpr *left=P0(R(Y)),*right=P1(R(Y)),*a=P0(left),*b=P0(right);
  const DefinitionExpr *joined=A(cons?cell:cat,a,b),*limit=A(add,U(nat,P1(left)),U(nat,P1(right)));
  const DefinitionExpr *first=cons?PAIR(A(cell,a,ZERO),P1(left)):left;
  return E(IMP(AND(A(bound,R(X),first),A(bound,R(X),right)),A(bound,R(X),PAIR(joined,limit))));
}
Symbol four_color_semantic_upper_join_body(DefinitionState *s) {
  return count_join(s,true,false);
}
Symbol four_color_semantic_lower_join_body(DefinitionState *s) {
  return count_join(s,false,false);
}
Symbol four_color_semantic_upper_cons_body(DefinitionState *s) {
  return count_join(s,true,true);
}
Symbol four_color_semantic_lower_cons_body(DefinitionState *s) {
  return count_join(s,false,true);
}

Symbol four_color_semantic_count_drop_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol same=require_local_count_equivalent(s),upper=require_local_count_upper(s),cons=require_list_cons(s);
  const DefinitionExpr *head=P0(P0(R(Y))),*tail=P1(P0(R(Y))),*rest=P1(R(Y));
  return E(IMP(AND(A(upper,R(X),PAIR(A(cons,head,ZERO),ZERO)),A(same,R(X),PAIR(tail,rest))),
    A(same,R(X),PAIR(A(cons,head,tail),rest))));
}
Symbol four_color_semantic_count_keep_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol same=require_local_count_equivalent(s),cons=require_list_cons(s);
  const DefinitionExpr *head=P0(P0(R(Y))),*tail=P1(P0(R(Y))),*rest=P1(R(Y));
  return E(IMP(A(same,R(X),PAIR(tail,rest)),
    A(same,R(X),PAIR(A(cons,head,tail),A(cons,head,rest)))));
}
Symbol four_color_semantic_count_join_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol same=require_local_count_equivalent(s),cat=require_list_concat(s);
  const DefinitionExpr *head=P0(P0(R(Y))),*tail=P1(P0(R(Y))),*a=P0(P1(R(Y))),*b=P1(P1(R(Y)));
  return E(IMP(AND(A(same,R(X),PAIR(head,a)),A(same,R(X),PAIR(tail,b))),
    A(same,R(X),PAIR(A(cat,head,tail),A(cat,a,b)))));
}

Symbol four_color_local_fit_count_empty_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol count=four_color_local_bound_require(s,LB_FIT_COUNT),len=require_list_length(s);
  return E(EQ(A(count,U(len,ZERO),PAIR(ZERO,R(Y))),ZERO));
}
Symbol four_color_semantic_root_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol len=require_list_length(s),norm=require_to_nat(s),add=four_color_structure_require(s,SC_ADD);
  Symbol box=four_color_discharge_require(s,DR_BOX),same=four_color_local_bound_require(s,LB_BOX_EQ);
  Symbol bound=require_local_data_bound(s),conclusion=four_color_local_bound_require(s,LB_CONCLUSION);
  const DefinitionExpr *n=U(norm,V0),*part=P0(V1),*tail=P1(P1(V1));
  const DefinitionExpr *pos=P0(tail),*neg=P0(P1(tail));
  const DefinitionExpr *twice=A(add,n,n),*width=A(add,n,A(add,twice,twice));
  return E(IMP(AND(EQ(U(len,R(Y)),width),AND(A(same,R(Y),U(box,part)),
    A(bound,R(X),PAIR(PAIR(R(Y),ZERO),PAIR(pos,neg))))),U(conclusion,R(X))));
}
static Symbol bound_impossible(DefinitionState *s,bool excluded,bool upper) {
  Operations o=operations(s);
  Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT);
  Symbol empty=four_color_parts_require(s,PT_EMPTY),below=four_color_local_bound_require(s,LB_SUB),ch=require_local_data_bound(s);
  const DefinitionExpr *state=upper?V0:P0(V1),*box=P0(state),*exclusions=P1(state);
  const DefinitionExpr *ex=A(at,exclusions,R(Y)),*index=A(lt,R(Y),U(len,exclusions));
  const DefinitionExpr *le=NOT(A(lt,U(len,box),U(len,ex)));
  const DefinitionExpr *witness=excluded?AND(index,AND(le,A(below,box,ex))):
    AND(A(lt,R(Y),U(len,box)),U(empty,A(at,box,R(Y))));
  const DefinitionExpr *goal=upper?A(require_local_count_upper(s),V0,V1):A(ch,V0,V1);
  return E(IMP(witness,goal));
}
Symbol four_color_semantic_charge_empty_body(DefinitionState *s) {
  return bound_impossible(s,false,false);
}
Symbol four_color_semantic_charge_excluded_body(DefinitionState *s) {
  return bound_impossible(s,true,false);
}
Symbol four_color_semantic_upper_empty_body(DefinitionState *s) {
  return bound_impossible(s,false,true);
}
Symbol four_color_semantic_upper_impossible_body(DefinitionState *s) {
  return bound_impossible(s,true,true);
}

static Symbol coordinate_bound(DefinitionState *s,bool upper) {
  Operations o=operations(s);
  Symbol bound=upper?require_local_count_upper(s):require_local_data_bound(s),cover=require_local_box_cover(s);
  const DefinitionExpr *state=upper?V0:P0(V1),*limits=upper?V1:P1(V1),*excluded=P1(state);
  const DefinitionExpr *left=PAIR(P0(R(Y)),excluded),*right=PAIR(P1(R(Y)),excluded);
  const DefinitionExpr *yes=upper?A(bound,left,limits):A(bound,V0,PAIR(left,limits));
  const DefinitionExpr *no=upper?A(bound,right,limits):A(bound,V0,PAIR(right,limits));
  return E(IMP(AND(A(cover,P0(state),R(Y)),AND(yes,no)),A(bound,V0,V1)));
}
Symbol four_color_semantic_charge_coordinate_body(DefinitionState *s) {
  return coordinate_bound(s,false);
}
Symbol four_color_semantic_upper_coordinate_body(DefinitionState *s) {
  return coordinate_bound(s,true);
}

Symbol four_color_semantic_charge_skip_excluded_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol charge=require_local_data_bound(s),upper=require_local_count_upper(s),cons=require_list_cons(s);
  const DefinitionExpr *state=P0(V1),*excluded=A(cons,R(Y),P1(state));
  const DefinitionExpr *child=PAIR(PAIR(P0(state),excluded),P1(V1));
  return E(IMP(AND(A(upper,state,PAIR(A(cons,R(Y),ZERO),ZERO)),A(charge,V0,child)),A(charge,V0,V1)));
}

static Symbol split_bound(DefinitionState *s,bool upper) {
  Operations o=operations(s);
  Symbol bound=upper?require_local_count_upper(s):require_local_data_bound(s),
    meet=four_color_local_bound_require(s,LB_MEET),cons=require_list_cons(s);
  Symbol len=require_list_length(s),lt=four_color_structure_require(s,SC_LT);
  const DefinitionExpr *state=upper?V0:P0(V1),*limits=upper?V1:P1(V1),*box=P0(state),*excluded=P1(state);
  const DefinitionExpr *left=PAIR(A(meet,box,R(Y)),excluded),*right=PAIR(box,A(cons,R(Y),excluded));
  const DefinitionExpr *yes=upper?A(bound,left,limits):A(bound,V0,PAIR(left,limits));
  const DefinitionExpr *no=upper?A(bound,right,limits):A(bound,V0,PAIR(right,limits));
  const DefinitionExpr *inside=NOT(A(lt,U(len,box),U(len,R(Y))));
  return E(IMP(AND(inside,AND(yes,no)),A(bound,V0,V1)));
}
Symbol four_color_semantic_charge_split_body(DefinitionState *s) {
  return split_bound(s,false);
}
Symbol four_color_semantic_upper_split_body(DefinitionState *s) {
  return split_bound(s,true);
}
Symbol four_color_semantic_upper_weaken_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol upper=require_local_count_upper(s),nat=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
  const DefinitionExpr *table=P0(V1),*limit=P1(V1);
  return E(IMP(AND(A(upper,V0,V1),NOT(A(lt,U(nat,R(Y)),U(nat,limit)))),
    A(upper,V0,PAIR(table,R(Y)))));
}

Symbol four_color_semantic_refine_meet_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol meet=four_color_local_bound_require(s,LB_MEET),refines=require_local_state_refines(s);
  return E(A(refines,R(X),PAIR(A(meet,V0,R(Y)),V1)));
}

Symbol four_color_semantic_upper_intersection_excluded_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),at=four_color_structure_require(s,SC_AT);
  Symbol meet=four_color_local_bound_require(s,LB_MEET),below=four_color_local_bound_require(s,LB_SUB);
  Symbol cons=require_list_cons(s),up=require_local_count_upper(s);
  const DefinitionExpr *box=V0,*excluded=V1,*target=P0(R(Y)),*index=P1(R(Y));
  const DefinitionExpr *forbidden=A(at,excluded,index),*intersection=A(meet,box,target);
  const DefinitionExpr *guard=AND(A(lt,index,U(len,excluded)),AND(NOT(A(lt,U(len,box),U(len,forbidden))),A(below,intersection,forbidden)));
  return E(IMP(guard,A(up,R(X),PAIR(A(cons,target,ZERO),ZERO))));
}

Symbol four_color_local_table_band_rows_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol table=require_local_table_within(s),within=require_local_range_within(s);
  Symbol len=require_list_length(s),at=four_color_structure_require(s,SC_AT);
  const DefinitionExpr *rows=AI(IN(B,L(U(len,R(X)))),A(within,A(at,L(R(X)),B),L(R(Y))));
  return E(EQ(A(table,R(X),R(Y)),rows));
}

Symbol four_color_local_table_band_list_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol table=require_local_table_within(s),within=require_local_range_within(s),fold=require_list_and_fold(s);
  return E(EQ(A(table,R(X),R(Y)),A(fold,R(X),A(within,B,L(R(Y))))));
}

Symbol four_color_table_band_empty_body(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_local_table_within(s),ZERO,R(Y)));
}

static Symbol table_band_constructor(DefinitionState *s,bool cell) {
  Operations o=operations(s);
  Symbol table=require_local_table_within(s),within=require_local_range_within(s);
  Symbol op=cell?require_list_cons(s):require_list_concat(s);
  const DefinitionExpr *first=A(cell?within:table,V0,R(Y));
  return E(EQ(A(table,A(op,V0,V1),R(Y)),AND(first,A(table,V1,R(Y)))));
}

Symbol four_color_table_band_cons_body(DefinitionState *s) { return table_band_constructor(s,true); }
Symbol four_color_table_band_cat_body(DefinitionState *s) { return table_band_constructor(s,false); }

Symbol four_color_semantic_count_band_zero_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol band=require_local_table_within(s),read=four_color_parts_require(s,PT_AT),apart=four_color_parts_require(s,PT_DISJOINT);
  Symbol same=require_local_count_equivalent(s);
  const DefinitionExpr *table=P0(R(Y)),*constraint=P1(R(Y));
  const DefinitionExpr *separated=A(apart,A(read,V0,P0(constraint)),P1(constraint));
  return E(IMP(AND(A(band,table,constraint),separated),A(same,R(X),PAIR(table,ZERO))));
}

Symbol four_color_semantic_charge_mixed_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol charge=require_local_data_bound(s),same=require_local_count_equivalent(s),below=require_local_pattern_count_below(s);
  Symbol mixed=require_local_mixed_count_upper(s),len=require_list_length(s),norm=require_to_nat(s);
  Symbol targets=four_color_local_bound_require(s,LB_TARGETS),sources=four_color_local_bound_require(s,LB_SOURCES);
  Symbol add=four_color_structure_require(s,SC_ADD);
  const DefinitionExpr *state=P0(V1),*limit=P1(V1),*residual=P0(R(Y));
  const DefinitionExpr *selected=P0(P1(R(Y))),*k=U(norm,P1(P1(R(Y))));
  const DefinitionExpr *same_targets=A(same,state,PAIR(U(targets,V0),residual));
  const DefinitionExpr *source_order=A(below,selected,U(sources,V0));
  const DefinitionExpr *count=A(mixed,state,PAIR(PAIR(residual,selected),k));
  const DefinitionExpr *allowance=EQ(A(add,k,P1(limit)),A(add,U(len,selected),P0(limit)));
  return E(IMP(AND(same_targets,AND(source_order,AND(count,allowance))),A(charge,V0,V1)));
}

Symbol four_color_source_subtable_empty_body(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_local_pattern_count_below(s),ZERO,R(Y)));
}

Symbol four_color_source_subtable_identity_body(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_local_pattern_count_below(s),R(X),R(X)));
}

static Symbol source_subtable_cons(DefinitionState *s,bool keep) {
  Operations o=operations(s);
  Symbol below=require_local_pattern_count_below(s),cons=require_list_cons(s);
  const DefinitionExpr *left=keep?A(cons,V0,R(Y)):R(Y);
  return E(IMP(A(below,R(Y),V1),A(below,left,A(cons,V0,V1))));
}

Symbol four_color_source_subtable_drop_body(DefinitionState *s) { return source_subtable_cons(s,false); }
Symbol four_color_source_subtable_keep_body(DefinitionState *s) { return source_subtable_cons(s,true); }

Symbol four_color_source_subtable_join_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol below=require_local_pattern_count_below(s),cat=require_list_concat(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(A(below,a,V0),A(below,b,V1)),A(below,A(cat,a,b),A(cat,V0,V1))));
}

Symbol four_color_semantic_cover_head_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol cover=require_local_box_cover(s),cons=require_list_cons(s);
  Symbol meet=four_color_parts_require(s,PT_MEET),su=require_natural_successor(s);
  const DefinitionExpr *head=V0,*tail=V1,*cut=U(su,R(Y));
  const DefinitionExpr *lo=A(cons,A(meet,head,PAIR(ZERO,cut)),tail);
  const DefinitionExpr *hi=A(cons,A(meet,head,PAIR(cut,ZERO)),tail);
  return E(A(cover,A(cons,head,tail),PAIR(lo,hi)));
}

Symbol four_color_semantic_cover_prefix_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol cover=require_local_box_cover(s),cons=require_list_cons(s);
  const DefinitionExpr *tail=P0(R(Y)),*children=P1(R(Y));
  const DefinitionExpr *left=A(cons,R(X),P0(children)),*right=A(cons,R(X),P1(children));
  return E(IMP(A(cover,tail,children),A(cover,A(cons,R(X),tail),PAIR(left,right))));
}

Symbol four_color_semantic_box_same_body(DefinitionState *s) {
  return E(A(four_color_local_bound_require(s,LB_BOX_EQ),R(X),R(X)));
}
Symbol four_color_local_exclusions_cover_image_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol covers=require_local_exclusions_cover(s),norm=require_to_list(s),image=require_function_image(s);
  return E(EQ(A(covers,R(X),R(Y)),SUBSET(U(image,U(norm,R(Y))),U(image,U(norm,R(X))))));
}
Symbol four_color_local_fit_count_zero_image_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol len=require_list_length(s),count=four_color_local_bound_require(s,LB_FIT_COUNT),
    fit=four_color_parts_require(s,PT_FIT),norm=require_to_list(s),image=require_function_image(s);
  const DefinitionExpr *zero=EQ(A(count,U(len,R(X)),PAIR(R(X),R(Y))),ZERO);
  const DefinitionExpr *missing=AI(IN(B,L(U(image,U(norm,R(X))))),NOT(A(fit,B,L(R(Y)))));
  return E(EQ(zero,missing));
}

Symbol four_color_guarded_match_boxes_avoid_body(DefinitionState *s) {
 Operations o=operations(s);
 Symbol len=require_list_length(s),boxes=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),
  count=four_color_local_bound_require(s,LB_FIT_COUNT),avoid=four_color_guarded_bound_require(s,GB_AVOID_ALL);
 const DefinitionExpr *n=U(len,R(X)),*excluded=A(boxes,n,R(X));
 return E(IMP(A(avoid,n,PAIR(R(Y),R(X))),EQ(A(count,U(len,excluded),PAIR(excluded,R(Y))),ZERO)));
}

Symbol four_color_semantic_guarded_root_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol len=require_list_length(s),normal=require_to_nat(s),add=four_color_structure_require(s,SC_ADD),
  decode=four_color_discharge_require(s,DR_BOX),same=four_color_local_bound_require(s,LB_BOX_EQ),
  boxes=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),bound=require_local_data_bound(s),
  vector=four_color_guarded_bound_require(s,GB_VECTOR_CONCLUSION);
 const DefinitionExpr *local=V0,*matches=V1,*n=U(normal,P0(local)),*twice=A(add,n,n),*width=A(add,n,A(add,twice,twice));
 const DefinitionExpr *part=P0(P1(local)),*pos=P0(P1(P1(P1(local)))),*neg=P0(P1(P1(P1(P1(local)))));
 const DefinitionExpr *excluded=A(boxes,U(len,matches),matches),*node=PAIR(PAIR(R(Y),excluded),PAIR(pos,neg));
 const DefinitionExpr *guard=AND(EQ(U(len,R(Y)),width),AND(A(same,R(Y),U(decode,part)),A(bound,local,node)));
 return E(IMP(guard,U(vector,R(X))));
}

Symbol four_color_semantic_source_root_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol len=require_list_length(s),normal=require_to_nat(s),add=four_color_structure_require(s,SC_ADD),
  decode=four_color_discharge_require(s,DR_BOX),same=four_color_local_bound_require(s,LB_BOX_EQ),
  boxes=four_color_semantic_bound_require(s,NB_MATCH_BOX_ALL),upper=require_local_count_upper(s),
  table=four_color_source_bound_require(s,SB_TABLE),vector=four_color_source_bound_require(s,SB_ACTIVE_VECTOR);
 const DefinitionExpr *local=V0,*root=P0(R(Y)),*matches=P1(R(Y)),
  *n=U(normal,P0(local)),*twice=A(add,n,n),*width=A(add,n,A(add,twice,twice));
 const DefinitionExpr *part=P0(P1(local)),*limit=P0(P1(P1(P1(local))));
 const DefinitionExpr *excluded=A(boxes,U(len,matches),matches);
 const DefinitionExpr *guard=AND(EQ(U(len,root),width),AND(A(same,root,U(decode,part)),
   A(upper,PAIR(root,excluded),PAIR(U(table,R(X)),limit))));
 return E(IMP(guard,A(vector,R(X),matches)));
}

Symbol four_color_semantic_source_map_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol len=require_list_length(s),checked=four_color_guarded_bound_require(s,GB_MATCH_ALL),
  hubs=four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),cover=require_local_exclusions_cover(s),
  vector=four_color_source_bound_require(s,SB_ACTIVE_VECTOR),map=four_color_source_bound_require(s,SB_MAP_CONCLUSION);
 const DefinitionExpr *size=U(len,R(Y)),*hub=P0(V0);
 const DefinitionExpr *guard=AND(A(cover,V1,R(Y)),AND(A(checked,size,R(Y)),
   AND(A(hubs,size,PAIR(hub,R(Y))),A(vector,R(X),R(Y)))));
 return E(IMP(guard,U(map,R(X))));
}

Symbol four_color_semantic_map_root_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol len=require_list_length(s),lt=four_color_structure_require(s,SC_LT),next=require_natural_successor(s),
  valid=four_color_discharge_require(s,DR_VALID),site=four_color_local_bound_require(s,LB_SITE_VALID_ALL),
  checked=four_color_guarded_bound_require(s,GB_MATCH_ALL),hubs=four_color_semantic_bound_require(s,NB_MATCH_HUB_ALL),
  vector=four_color_guarded_bound_require(s,GB_VECTOR_CONCLUSION),map=four_color_guarded_bound_require(s,GB_MAP_CONCLUSION);
 const DefinitionExpr *local=V0,*matches=V1,*n=P0(local),*part=P0(P1(local)),*sites=P0(P1(P1(local)));
 const DefinitionExpr *two=U(next,U(next,ZERO)),*count=U(len,matches);
 const DefinitionExpr *header=AND(NOT(A(lt,n,two)),AND(U(valid,part),AND(EQ(U(len,part),n),A(site,U(len,sites),local))));
 const DefinitionExpr *guard=AND(header,AND(A(checked,count,matches),AND(A(hubs,count,PAIR(n,matches)),U(vector,R(X)))));
 return E(IMP(guard,U(map,R(X))));
}

Symbol four_color_semantic_exclusions_empty_body(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_local_exclusions_cover(s),R(X),ZERO));
}
Symbol four_color_semantic_exclusions_same_body(DefinitionState *s) {
  return E(A(require_local_exclusions_cover(s),R(X),R(X)));
}
Symbol four_color_semantic_exclusions_cons_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol covers=require_local_exclusions_cover(s),len=require_list_length(s),
    lt=four_color_structure_require(s,SC_LT),at=four_color_structure_require(s,SC_AT),cons=require_list_cons(s);
  const DefinitionExpr *head=P0(R(Y)),*tail=P0(P1(R(Y))),*i=P1(P1(R(Y)));
  return E(IMP(AND(A(lt,i,U(len,R(X))),AND(EQ(A(at,R(X),i),head),A(covers,R(X),tail))),
    A(covers,R(X),A(cons,head,tail))));
}
Symbol four_color_semantic_refine_contained_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol refines=require_local_state_refines(s),covers=require_local_exclusions_cover(s),
    len=require_list_length(s),sub=four_color_local_bound_require(s,LB_SUB);
  const DefinitionExpr *box=P0(R(Y));
  return E(IMP(AND(EQ(U(len,V0),U(len,box)),AND(A(sub,box,V0),A(covers,P1(R(Y)),V1))),
    A(refines,R(X),R(Y))));
}
Symbol four_color_semantic_refine_exclusion_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol refine=require_local_state_refines(s),cons=require_list_cons(s);
  return E(A(refine,R(X),PAIR(V0,A(cons,R(Y),V1))));
}
static Symbol add_exclusions(DefinitionState *s,bool upper) {
  Operations o=operations(s);
  Symbol bound=upper?require_local_count_upper(s):require_local_count_lower(s);
  return E(IMP(A(bound,PAIR(V0,ZERO),R(Y)),A(bound,R(X),R(Y))));
}
Symbol four_color_semantic_upper_exclusions_body(DefinitionState *s) {
  return add_exclusions(s,true);
}
Symbol four_color_semantic_lower_exclusions_body(DefinitionState *s) {
  return add_exclusions(s,false);
}

Symbol four_color_semantic_count_upper_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol same=require_local_count_equivalent(s),upper=require_local_count_upper(s),len=require_list_length(s);
  return E(IMP(A(same,R(X),R(Y)),A(upper,R(X),PAIR(P0(R(Y)),U(len,P1(R(Y)))))));
}
Symbol four_color_semantic_count_drop_separated_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol same=require_local_count_equivalent(s),cons=require_list_cons(s),read=four_color_parts_require(s,PT_AT),
    apart=four_color_parts_require(s,PT_DISJOINT);
  const DefinitionExpr *head=P0(P0(R(Y))),*i=P1(P0(R(Y))),*tail=P0(P1(R(Y))),*rest=P1(P1(R(Y)));
  const DefinitionExpr *separated=A(apart,A(read,V0,i),A(read,head,i));
  return E(IMP(AND(separated,A(same,R(X),PAIR(tail,rest))),A(same,R(X),PAIR(A(cons,head,tail),rest))));
}
