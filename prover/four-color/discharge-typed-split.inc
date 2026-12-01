#include "definitions/four-color/part-split.h"
#include "order-internal.h"

static Theorem typed_cell_chain(Theorem first,Theorem second){
 ThmBody left=view(get_thm(first)->y,equality_axioms.Eq),right=view(get_thm(second)->y,equality_axioms.Eq);
 if(left.y!=right.x)first=fol_align_conclusion(first,eq_value(left.x,right.x));
 return logic_eq_transitive(first,second);
}

static Theorem discharge_sector_valid_fields(DefinitionState *s,Symbol target){
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);
 (void)list_equation(s,"natural-and-fold-round",X,Y);
 Symbol valid=four_color_discharge_require(s,DR_SECTOR_VALID),fields=four_color_discharge_require(s,DR_FIELDS_ALL),
  row=four_color_discharge_require(s,DR_FIELDS_ROW),range=four_color_discharge_require(s,DR_RANGE_VALID),
  at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  add=four_color_structure_require(s,SC_ADD),same=four_color_parts_require(s,PT_SAME),
  len=require_list_length(s),nat=require_to_nat(s),next=require_natural_successor(s);
 DischargeOrdinals n={.s=s,.normal=nat,.next=next,.natural=require_natural(s),.succ=require_successor(s),
  .identity=arithmetic_template(s,"to-nat-identity")};
 FolOperator ops[]={{valid,0,1},{fields,0,2},{row,0,2},{at,0,2},{lt,0,2},{add,0,2},{len,0,1},
  {nat,0,1},{next,0,1},{same,0,2},{range,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 Theorem definition=opened(valid,X,X);
 ThmBody tag=view(get_thm(definition)->f,boolean.And),size=view(tag.y,boolean.And),
  checks=view(size.y,boolean.And),scan=view(checks.x,fields);
 Theorem scan_size=fol_equal(scan.x,n.raw[5]);
 Theorem natural=proof_trans(n.typed[5],proof_symm(proof_diagonal_congruence(n.natural,scan_size)));
 Symbol b=context.Bvar0,body=term(row,b,ctx_lift(X));
 Theorem meaning=opened(row,b,ctx_lift(X));
 Theorem base=chain(meaning,discharge_condition_round(s,get_thm(meaning)->f,range));
 base=chain(base,ite_rewrite(proof_symm(meaning),proof_refl(boolean.True),proof_refl(boolean.False)));
 base=chain(base,proof_symm(ite_round_definition(body)));
 Theorem quantified=four_color_bounded_row_law_with_round(s,fields,row,scan.x,X,logic_from_truth(boolean.True,natural),base);
 Theorem value=proof_congruence(boolean.And,exact_value(logic_close(quantified)),proof_refl(checks.y));
 value=proof_congruence(boolean.And,proof_refl(size.x),value);
 value=proof_congruence(boolean.And,proof_refl(tag.x),value);
 Theorem result=chain(definition,value);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(fol_equal(goal.x,get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(eq_introduce(result));
}

static Theorem discharge_part_valid_rows(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"discharge-sector-valid-fields",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);
 (void)list_equation(s,"natural-and-fold-round",X,Y);
 Symbol valid=four_color_discharge_require(s,DR_VALID),sector=four_color_discharge_require(s,DR_SECTOR_VALID),
  rows=four_color_discharge_require(s,DR_VALID_ALL),row=four_color_discharge_require(s,DR_VALID_ROW),
  at=four_color_structure_require(s,SC_AT),len=require_list_length(s),b=context.Bvar0;
 FolOperator ops[]={{valid,0,1},{sector,0,1},{rows,0,2},{row,0,2},{at,0,2},{len,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem definition=opened(valid,X,X);
 ThmBody scan=view(get_thm(definition)->f,rows);
 Theorem meaning=opened(row,b,ctx_lift(X));
 ThmBody cell=view(get_thm(meaning)->f,sector);
 Theorem checked=exact_value(four_color_finitary_fact(s,"discharge-sector-valid-fields",cell.x,Y));
 Theorem round=round_discharge_definition(chain(meaning,checked));
 round=chain(round,proof_symm(ite_round_definition(get_thm(meaning)->out)));
 Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",X,Y));
 Theorem folded=four_color_bounded_row_law_with_round(s,rows,row,scan.x,X,natural,round);
 Theorem quantified=chain(definition,exact_value(logic_close(folded)));
 ThmBody all=view(get_thm(quantified)->f,quantifiers.AllImpl);
 Theorem result=chain(quantified,proof_congruence(quantifiers.AllImpl,proof_refl(all.x),meaning));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(fol_equal(goal.x,get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(eq_introduce(result));
}

static Theorem discharge_typed_split_fields(DefinitionState *s,Symbol target){
 (void)list_equation(s,"list-length-empty",X,Y);
 (void)list_equation(s,"list-cons-length",X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol split=four_color_part_split_require(s,TS_SECTOR_SPLIT),tag=four_color_part_split_require(s,TS_TAG),
  meet=four_color_parts_require(s,PT_MEET),add=four_color_structure_require(s,SC_ADD),
  cons=require_list_cons(s),at=four_color_structure_require(s,SC_AT),len=require_list_length(s);
 Theorem head=four_color_structural_law(s,"at-head",term(at,term(cons,X,Y),boolean.False),X);
 Theorem tail=four_color_structural_law(s,"at-tail",term(at,term(cons,boolean.P0,boolean.P1),unary(n.next,Y)),
  term(at,boolean.P1,unary(n.normal,Y)));
 FolOperator ops[]={{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},{len,0,1},{cons,0,2},
  {at,0,2},{split,0,2},{tag,0,2},{meet,0,2},{add,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,4);
 Theorem def=opened(split,X,Y);
 ThmBody sector=view(get_thm(def)->f,boolean.Pair);
 Symbol word=sector.y,rest=word;
 Theorem first=proof_diagonal_congruence(boolean.P0,def);
 first=chain(first,fol_equal(get_thm(first)->f,sector.x));
 Theorem fields=proof_diagonal_congruence(boolean.P1,def);
 fields=chain(fields,fol_equal(get_thm(fields)->f,word));
 ThmBody cells[5];
 for(unsigned i=0;i<5;++i){cells[i]=view(rest,cons);rest=cells[i].y;}
 Theorem width=list_equation(s,"list-length-empty",X,Y);
 for(unsigned i=5;i-->0;){
  Theorem length=list_equation(s,"list-cons-length",cells[i].x,cells[i].y);
  width=chain(length,proof_diagonal_congruence(n.next,width));
 }
 width=chain(proof_diagonal_congruence(len,fields),width);
 Theorem rows[5];
 for(unsigned i=0;i<5;++i){
  Theorem read=proof_congruence(at,fields,proof_refl(n.raw[i]));
  rows[i]=under(boolean.True,chain(read,discharge_cons_coordinate(&n,word,i,head,tail)));
 }
 Theorem conclusion=rows[4];
 for(unsigned i=4;i-->0;)conclusion=bool_implications_conjoin(rows[i],conclusion);
 conclusion=bool_implications_conjoin(under(boolean.True,width),conclusion);
 conclusion=bool_implications_conjoin(under(boolean.True,first),conclusion);
 Theorem result=logic_close(fol_align_conclusion(conclusion,get_thm(opened(target,X,Y))->f));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_typed_boundary(const DischargeOrdinals *n,Symbol g,Symbol source,Theorem closed){
 DefinitionState *s=n->s;
 Symbol cut=term(n->normal,source,source);
 Theorem number=logic_from_truth(g,proof_equation(proof_template_instantiate(closed,source,Y)));
 Theorem addition=use(four_color_add_natural(s,cut,n->raw[1]),number);
 ThmBody added=view(get_thm(addition)->y,equality_axioms.Eq);
 ThmBody operands=view(added.y,n->integer);
 Theorem one=chain(n->fixed[1],n->literal[1]);
 Theorem sum=proof_congruence(n->integer,proof_refl(operands.x),one);
 addition=logic_eq_transitive(addition,under(g,chain(proof_refl(added.y),sum)));
 Theorem next=arithmetic_natural_successor_add(s,number);
 ThmBody successor=view(get_thm(next)->y,equality_axioms.Eq);
 addition=fol_align_conclusion(addition,eq_value(added.x,successor.y));
 addition=logic_eq_transitive(addition,logic_eq_symmetry(next));
 Theorem native_next=opened(n->next,source,source);
 FolFold aliases,successor_view;
 fol_unfold_begin(&aliases,n->normal);
 fol_unfold_begin(&successor_view,n->next);
 addition=fol_align_conclusion(addition,eq_value(added.x,get_thm(native_next)->f));
 fol_fold_end(&successor_view);
 fol_fold_end(&aliases);
 return logic_eq_transitive(addition,under(g,proof_symm(native_next)));
}

static Theorem discharge_typed_split_intervals(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"degree-range-cut-with-floor",X,Y);
 (void)four_color_finitary_fact(s,"degree-range-cut-bounds",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem closed=arithmetic_template(s,"to-nat-closed");
 DischargeOrdinals n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol has=four_color_parts_require(s,PT_CONTAINS),lt=four_color_structure_require(s,SC_LT),
  z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{n.native,0,2},{n.integer,0,2},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},
  {n.succ,0,1},{has,0,2},{lt,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,degree=unary(n.normal,Y),five=n.raw[5];
 Theorem boundary=discharge_typed_boundary(&n,g,X,closed);

 Symbol low_range=term(boolean.Pair,ctx_lift(five),b),high_range=term(boolean.Pair,b,z);
 Theorem low=fol_object_congruence(boundary,term(has,low_range,ctx_lift(Y)));
 Theorem high=fol_object_congruence(boundary,term(has,high_range,ctx_lift(Y)));
 Theorem ordinary=four_color_finitary_fact(s,"degree-range-cut-bounds",X,Y);
 Theorem high_cut=logic_and_right(logic_from_truth(g,ordinary));
 ThmBody high_fact=view(get_thm(high_cut)->y,equality_axioms.Eq);
 high=fol_align_conclusion(high,eq_value(view(get_thm(high)->y,equality_axioms.Eq).x,high_fact.x));
 high=logic_eq_transitive(high,high_cut);
 Theorem with_floor=four_color_finitary_fact(s,"degree-range-cut-with-floor",term(boolean.Pair,five,X),Y);
 ThmBody low_fact=view(get_thm(with_floor)->f,equality_axioms.Eq);
 ThmBody low_tests=view(low_fact.y,boolean.And);
 low=fol_align_conclusion(low,eq_value(view(get_thm(low)->y,equality_axioms.Eq).x,low_fact.x));
 low=logic_eq_transitive(low,logic_from_truth(g,with_floor));
 Theorem comparison=proof_congruence(lt,proof_refl(degree),n.fixed[5]);
 Theorem floor=fol_rewrite_reverse(logic_assume(g),proof_diagonal_congruence(boolean.Not,comparison));
 floor=fol_align_conclusion(floor,low_tests.x);
 Symbol allowed=both(g,low_fact.y),upper=both(g,low_tests.y);
 Theorem forward=logic_curry(logic_extract(allowed,low_tests.y));
 Theorem backward=bool_implications_conjoin(logic_weaken(upper,floor),logic_extract(upper,low_tests.y));
 low=logic_eq_transitive(low,logic_equivalence(forward,logic_curry(backward)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(low,high),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem typed_bounds_for_pair(const DischargeOrdinals *n,Symbol valid,Symbol lt,Symbol lo,Symbol hi,
                                     Theorem low_normal,Theorem high_normal){
 Symbol word=term(boolean.Pair,lo,hi),z=boolean.False;
 Theorem low=proof_diagonal_congruence(n->normal,fol_equal(unary(boolean.P0,word),lo));
 Theorem high=proof_diagonal_congruence(n->normal,fol_equal(unary(boolean.P1,word),hi));
 low=chain(low,low_normal);
 high=chain(high,high_normal);
 Theorem first=proof_diagonal_congruence(boolean.Not,proof_congruence(lt,low,proof_refl(n->raw[5])));
 Theorem last=proof_diagonal_congruence(boolean.Not,proof_congruence(lt,proof_refl(n->raw[9]),low));
 Theorem finite=proof_congruence(boolean.And,proof_congruence(lt,low,high),
  proof_diagonal_congruence(boolean.Not,proof_congruence(lt,proof_refl(n->raw[9]),high)));
 Theorem upper=proof_congruence(boolean.Or,proof_congruence(equality_axioms.Eq,high,proof_refl(z)),finite);
 Theorem definition=opened(valid,word,word);
 Theorem result=proof_congruence(boolean.And,first,proof_congruence(boolean.And,last,upper));
 return chain(definition,result);
}

static Theorem discharge_typed_split_valid_intervals(DefinitionState *s,Symbol target){
 const char *const deps[]={"degree-range-cut-order","degree-range-strict-split"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem closed=arithmetic_template(s,"to-nat-closed"),idempotent=arithmetic_template(s,"to-nat-idempotent");
 DischargeOrdinals n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol lt=four_color_structure_require(s,SC_LT),meet=four_color_parts_require(s,PT_MEET),
  valid=four_color_discharge_require(s,DR_RANGE_VALID),z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{n.native,0,2},{n.integer,0,2},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},
  {n.succ,0,1},{lt,0,2},{meet,0,2},{valid,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,9);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,lo_raw=unary(boolean.P0,X),hi_raw=unary(boolean.P1,X),lo=unary(n.normal,lo_raw),
  hi=unary(n.normal,hi_raw),five=n.raw[5],nine=n.raw[9],end=unary(n.next,Y),cut=unary(n.normal,Y);
 Theorem given=logic_assume(g);
 Theorem old=fol_rewrite(logic_and_left(given),opened(valid,X,X));
 Theorem lo_min=logic_and_left(old),lo_max=logic_and_left(logic_and_right(old)),hi_bounds=logic_and_right(logic_and_right(old));
 Theorem tests=logic_and_right(given),limits=logic_and_right(tests),each=logic_and_right(limits);
 Theorem order=logic_and_left(each),hi_room=logic_and_right(each);
 Symbol limitless=eq_value(hi,z);
 Theorem boundary=discharge_typed_boundary(&n,g,Y,closed);
 Theorem shift=fol_object_congruence(boundary,term(boolean.Or,ctx_lift(limitless),term(lt,b,ctx_lift(hi))));
 hi_room=fol_eq_rewrite_bounded(hi_room,shift,NULL);
 Theorem lower_floor=proof_diagonal_congruence(boolean.Not,proof_congruence(lt,proof_refl(lo),n.fixed[5]));
 Theorem lower_bound=fol_rewrite_reverse(lo_min,lower_floor);
 Theorem inequalities=bool_implications_conjoin(lower_bound,bool_implications_conjoin(order,hi_room));
 Theorem endpoints=use(four_color_finitary_fact(s,deps[1],term(boolean.Pair,X,five),Y),inequalities);
 Theorem lo_inside=fol_rewrite_reverse(order,exact_value(four_color_finitary_fact(s,deps[0],lo_raw,Y)));
 Theorem min_order=exact_value(four_color_finitary_fact(s,deps[0],five,Y));
 Theorem min_input=proof_diagonal_congruence(boolean.Not,proof_congruence(lt,proof_refl(cut),n.fixed[5]));
 Theorem min_known=fol_rewrite_reverse(logic_and_left(tests),min_input);
 Theorem size=fol_rewrite_reverse(min_known,min_order);
 size=fol_rewrite(size,proof_congruence(lt,n.fixed[5],proof_refl(end)));
 Symbol below_five=term(lt,end,five),contrary=both(g,below_five);
 Theorem relation=four_color_natural_order_rule(s,lt,term(boolean.Pair,five,term(boolean.Pair,end,five)),true);
 Theorem cycle=use(relation,bool_implications_conjoin(logic_weaken(contrary,size),logic_extract(contrary,below_five)));
 Theorem irreflexive=logic_from_truth(contrary,four_color_natural_order_rule(s,lt,five,false));
 Theorem end_min=discharge_reject(logic_contradiction(cycle,irreflexive,z),below_five);
 Theorem max_order=exact_value(four_color_finitary_fact(s,deps[0],nine,Y));
 Theorem negate=proof_diagonal_congruence(boolean.Not,max_order);
 ThmBody reflected=view(get_thm(max_order)->f,boolean.Not);
 negate=chain(negate,proof_equation_symm(proof_instantiate(boolean.involution,reflected.x,Y)));
 Theorem max_input=proof_congruence(lt,proof_refl(cut),n.fixed[9]);
 Theorem max_known=fol_rewrite_reverse(logic_and_left(limits),max_input);
 Theorem end_max=fol_rewrite_reverse(max_known,negate);
 end_max=fol_rewrite(end_max,proof_diagonal_congruence(boolean.Not,proof_congruence(lt,n.fixed[9],proof_refl(end))));

 ThmBody bounds=view(get_thm(hi_bounds)->y,boolean.Or),finite=view(bounds.y,boolean.And);
 ThmBody room=view(get_thm(hi_room)->y,boolean.Or);
 hi_room=fol_align_conclusion(hi_room,term(boolean.Or,bounds.x,room.y));
 Symbol high_tests=term(boolean.Or,bounds.x,both(room.y,finite.y));
 const Symbol atoms[]={bounds.x,finite.x,finite.y,room.y};
 Theorem retain=boolean_tautology(term(boolean.Impl,both(get_thm(hi_bounds)->y,get_thm(hi_room)->y),high_tests),4,atoms);
 Theorem hi_valid=use(retain,bool_implications_conjoin(hi_bounds,hi_room));
 Theorem low_valid=logic_or_intro(bool_implications_conjoin(lo_inside,end_max),eq_value(end,z),true);

 Theorem lo_normal=exact_value(proof_equation(proof_template_instantiate(idempotent,lo_raw,Y)));
 Theorem hi_normal=exact_value(proof_equation(proof_template_instantiate(idempotent,hi_raw,Y)));
 Theorem end_normal=four_color_structural_law(s,"nat-normal-successor",unary(n.normal,unary(n.next,X)),unary(n.next,X));
 end_normal=proof_equation(proof_template_instantiate(end_normal,Y,X));
 Theorem low=fol_rewrite_reverse(bool_implications_conjoin(lo_min,bool_implications_conjoin(lo_max,low_valid)),
  typed_bounds_for_pair(&n,valid,lt,lo,end,lo_normal,end_normal));
 Theorem high=fol_rewrite_reverse(bool_implications_conjoin(end_min,bool_implications_conjoin(end_max,hi_valid)),
  typed_bounds_for_pair(&n,valid,lt,end,hi,end_normal,hi_normal));
 Symbol low_mask=term(boolean.Pair,ctx_lift(five),b),high_mask=term(boolean.Pair,b,z);
 Theorem native_low=fol_object_congruence(boundary,term(meet,ctx_lift(X),low_mask));
 Theorem native_high=fol_object_congruence(boundary,term(meet,ctx_lift(X),high_mask));
 Theorem old_shapes[2]={logic_and_left(endpoints),logic_and_right(endpoints)};
 Theorem native_shapes[2]={native_low,native_high},field_valid[2]={low,high},results[2];
 for(unsigned i=0;i<2;++i){
  ThmBody actual=view(get_thm(native_shapes[i])->y,equality_axioms.Eq),canonical=view(get_thm(old_shapes[i])->y,equality_axioms.Eq);
  Theorem eq=fol_align_conclusion(native_shapes[i],eq_value(actual.x,canonical.x));
  eq=logic_eq_transitive(eq,old_shapes[i]);
  results[i]=discharge_move(field_valid[i],logic_eq_symmetry(eq),unary(valid,b));
 }
 Theorem result=fol_align_conclusion(bool_implications_conjoin(results[0],results[1]),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem typed_good_sector_fields(DefinitionState *s,Symbol good,Symbol sector,Symbol spec,Theorem known){
 Theorem definition=opened(good,sector,spec);
 ThmBody parts=view(get_thm(definition)->f,boolean.And);
 known=fol_rewrite(known,ite_round_definition(term(good,sector,spec)));
 known=fol_rewrite(known,ite_rewrite(definition,proof_refl(boolean.True),proof_refl(boolean.False)));
 known=fol_rewrite(known,ite_round_and(parts.x,parts.y));
 Theorem validity=exact_value(four_color_finitary_fact(s,"discharge-sector-valid-fields",sector,Y));
 Theorem first=fol_rewrite_reverse(logic_and_left(known),round_discharge_definition(validity));
 Theorem second=fol_rewrite_reverse(logic_and_right(known),logic_proposition(parts.y));
 return bool_implications_conjoin(first,second);
}

typedef struct {
 const DischargeOrdinals *n;
 Symbol lt,tag;
} TypedSectorRank;

static Theorem typed_first_two_slots(unsigned rank,Theorem index,void *data){
 const TypedSectorRank *v=data;
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(index)->x,b=context.Bvar0,two=n->raw[2],limit=term(n->native,v->tag,two);
 Theorem numeral=logic_eq_transitive(index,under(g,proof_symm(n->literal[rank])));
 Theorem bound=fol_object_congruence(numeral,term(n->native,b,ctx_lift(two)));
 bound=logic_eq_transitive(bound,under(g,native_plus_two(n,rank)));
 Theorem inside[2];
 for(unsigned i=0;i<2;++i){
  Theorem value=opened(v->lt,n->raw[i],n->raw[rank+2]);
  Theorem conversion=proof_congruence(sets.In,n->literal[i],chain(n->fixed[rank+2],n->literal[rank+2]));
  value=chain(value,conversion);
  Theorem actual=logic_from_truth(g,four_color_ordinal_literal_member(n->s,i,rank+2));
  actual=fol_rewrite_reverse(actual,value);
  inside[i]=discharge_move(actual,logic_eq_symmetry(bound),term(v->lt,ctx_lift(n->raw[i]),b));
  inside[i]=fol_align_conclusion(inside[i],term(v->lt,n->raw[i],limit));
 }
 return bool_implications_conjoin(inside[0],inside[1]);
}

static Theorem typed_retained_tag(Symbol tag,Symbol sector,Symbol location,Theorem kept){
 Theorem definition=opened(tag,sector,location);
 Symbol test=view(get_thm(definition)->f,conditional.Ite).x;
 kept=fol_align_conclusion(kept,unary(boolean.Not,test));
 return discharge_ite_case(definition,kept,false);
}

static Theorem discharge_typed_split_retained_location(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"discharge-sector-valid-fields",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem idempotent=arithmetic_template(s,"to-nat-idempotent");
 DischargeOrdinals n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")};
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),tag=four_color_part_split_require(s,TS_TAG),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),
  lt=four_color_structure_require(s,SC_LT),sub=four_color_structure_require(s,SC_SUB),z=boolean.False,
  b=context.Bvar0;
 FolOperator ops[]={{good,0,2},{tag,0,2},{valid,0,1},{at,0,2},{lt,0,2},{sub,0,2},{n.native,0,2},
  {n.integer,0,2},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,raw=unary(boolean.P0,Y),loc=unary(n.normal,raw),old_tag=unary(n.normal,unary(boolean.P0,X)),
  two=n.raw[2],limit=term(n.native,old_tag,two);
 Theorem guard=logic_assume(g),kept=logic_and_right(guard);
 Theorem original=typed_good_sector_fields(s,good,X,Y,logic_and_left(guard));
 Theorem checks=logic_and_right(logic_and_right(original)),available=logic_and_left(checks);
 Theorem tag_read=typed_retained_tag(tag,X,raw,kept);
 Theorem normal=exact_value(proof_equation(proof_template_instantiate(idempotent,raw,Y)));
 Symbol tag_zero=eq_value(old_tag,z);
 Theorem comparison=proof_congruence(lt,normal,proof_refl(two));
 comparison=proof_diagonal_congruence(boolean.Not,comparison);
 Theorem retained=proof_diagonal_congruence(boolean.Not,proof_congruence(boolean.And,proof_refl(tag_zero),comparison));
 Theorem normal_tag=typed_retained_tag(tag,X,loc,fol_rewrite_reverse(kept,retained));

 Theorem valid_fields=exact_value(four_color_finitary_fact(s,"discharge-sector-valid-fields",X,Y));
 Theorem rank=logic_and_left(fol_rewrite(logic_and_left(original),valid_fields));
 rank=fol_rewrite(rank,opened(lt,old_tag,n.raw[4]));
 Theorem ordinal=chain(n.fixed[4],n.literal[4]);
 rank=fol_rewrite(rank,proof_congruence(sets.In,proof_refl(old_tag),ordinal));
 Symbol first=term(lt,z,limit),second=term(lt,n.raw[1],limit);
 TypedSectorRank geometry={.n=&n,.lt=lt,.tag=old_tag};
 Theorem slots=four_color_ordinal_cases(s,old_tag,4,rank,both(first,second),typed_first_two_slots,&geometry);

 Symbol avail=get_thm(available)->y,active=term(lt,loc,limit);
 ThmBody first_choice=view(avail,conditional.Ite),on_zero=view(first_choice.y,boolean.Pair),
  second_choice=view(on_zero.y,conditional.Ite);
 Symbol spoke=first_choice.x,hat=second_choice.x,not_spoke=unary(boolean.Not,spoke),not_hat=unary(boolean.Not,hat);
 Symbol head=both(g,spoke),tail=both(g,not_spoke),hat_case=both(tail,hat),fan_case=both(tail,not_hat);
 Theorem head_test=logic_extract(head,spoke),hat_test=logic_extract(hat_case,hat);
 Theorem accepts_spoke=discharge_ite_case(proof_refl(avail),head_test,true);
 Theorem plain=fol_eq_rewrite_bounded(logic_weaken(head,available),accepts_spoke,NULL);
 Symbol location_test=term(lt,b,ctx_lift(limit));
 Theorem first_slot=discharge_move(logic_weaken(head,logic_and_left(slots)),logic_eq_symmetry(head_test),location_test);
 Theorem second_slot=discharge_move(logic_weaken(hat_case,logic_and_right(slots)),logic_eq_symmetry(hat_test),location_test);
 Theorem fans=discharge_ite_case(proof_refl(avail),logic_extract(fan_case,not_spoke),false);
 Theorem fan_choice=discharge_ite_case(proof_refl(on_zero.y),logic_extract(fan_case,not_hat),false);
 fans=logic_eq_transitive(fans,fan_choice);
 Theorem fan=logic_and_right(fol_eq_rewrite_bounded(logic_weaken(fan_case,available),fans,NULL));
 Symbol fan_bound=term(lt,ctx_lift(loc),term(n.native,b,ctx_lift(two)));
 fan=discharge_move(fan,logic_weaken(fan_case,normal_tag),fan_bound);
 Theorem rest=c4_case_split(tail,hat,fol_align_conclusion(second_slot,active),fol_align_conclusion(fan,active));
 Theorem present=c4_case_split(g,spoke,fol_align_conclusion(first_slot,active),rest);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(tag_read,bool_implications_conjoin(present,logic_curry(plain))),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

#include "discharge-typed-retained.inc"

static Theorem discharge_typed_split_sector_valid(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-typed-promotion-sector","discharge-typed-split-retained-sector"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),build=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_SECTOR_VALID),lt=four_color_structure_require(s,SC_LT),
  next=require_natural_successor(s),nat=require_to_nat(s);
 FolOperator ops[]={{good,0,2},{build,0,2},{valid,0,1},{lt,0,2},{next,0,1},{nat,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem promoted=four_color_finitary_fact(s,deps[0],X,Y),retained=four_color_finitary_fact(s,deps[1],X,Y);
 ThmBody premise=view(view(get_thm(promoted)->f,boolean.Impl).x,boolean.And);
 Symbol g=goal.x,mode=premise.y;
 Theorem yes=use(promoted,logic_assume(both(g,mode)));
 Theorem no=use(retained,logic_assume(both(g,unary(boolean.Not,mode))));
 Theorem result=fol_align_conclusion(c4_case_split(g,mode,yes,no),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_typed_split_valid_part(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-part-valid-rows","discharge-sector-valid-fields","part-fit-typed-split-update"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 Symbol good=four_color_part_split_require(s,TS_GOOD),split=four_color_part_split_require(s,TS_SPLIT),
  build=four_color_part_split_require(s,TS_SECTOR_SPLIT),valid=four_color_discharge_require(s,DR_VALID),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),at=four_color_structure_require(s,SC_AT),
  nat=require_to_nat(s),len=require_list_length(s),b=context.Bvar0;
 FolOperator ops[]={{good,0,2},{split,0,2},{build,0,2},{valid,0,1},{sector,0,1},{at,0,2},{nat,0,1},{len,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,output=term(split,X,Y);
 Theorem given=logic_assume(g),accepted=logic_and_left(given),chosen=logic_and_right(given);
 Theorem updated=use(four_color_finitary_fact(s,deps[2],X,Y),accepted);
 Theorem width=logic_and_left(logic_and_right(updated)),rows=logic_and_right(logic_and_right(updated));

 Theorem meaning=opened(good,X,Y);
 ThmBody check=view(get_thm(meaning)->f,boolean.And);
 Theorem checked=fol_rewrite(accepted,ite_round_definition(term(good,X,Y)));
 checked=fol_rewrite(checked,ite_rewrite(meaning,proof_refl(boolean.True),proof_refl(boolean.False)));
 checked=fol_rewrite(checked,ite_round_and(check.x,check.y));
 Theorem old_meaning=exact_value(four_color_finitary_fact(s,deps[0],X,Y));
 Theorem before=fol_rewrite_reverse(logic_and_left(checked),round_discharge_definition(old_meaning));
 before=fol_rewrite(before,old_meaning);
 Symbol selected=view(get_thm(chosen)->y,sector).x;
 Theorem selected_valid=exact_value(four_color_finitary_fact(s,deps[1],selected,Y));
 chosen=fol_rewrite(chosen,round_discharge_definition(selected_valid));

 Theorem after_meaning=exact_value(four_color_finitary_fact(s,deps[0],output,Y));
 Symbol target_rows=get_thm(after_meaning)->f,i=fol_witness(target_rows,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(target_rows,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x),read=term(at,output,i);
 Theorem member=logic_extract(h,point.x);
 Theorem old_member=discharge_move(member,logic_weaken(h,width),set_in(ctx_lift(i),b));
 Theorem old_row=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,before),i),old_member,NULL);
 Theorem value=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,rows),i),old_member,NULL);
 ThmBody equality=view(get_thm(value)->y,equality_axioms.Eq);
 ThmBody branch=view(equality.y,conditional.Ite);
 Symbol gate=branch.x,otherwise=unary(boolean.Not,gate),yes=both(h,gate),no=both(h,otherwise);
 Theorem at_index=logic_extract(yes,gate);
 Theorem changed=discharge_ite_case(proof_refl(equality.y),at_index,true);
 Symbol expression=term(build,term(at,ctx_lift(X),b),ctx_lift(unary(boolean.P1,Y)));
 Theorem same_index=fol_object_congruence(at_index,expression);
 changed=logic_eq_transitive(logic_weaken(yes,value),changed);
 changed=fol_align_conclusion(changed,eq_value(read,view(get_thm(same_index)->y,equality_axioms.Eq).x));
 changed=logic_eq_transitive(changed,same_index);
 changed=fol_align_conclusion(changed,eq_value(read,selected));
 Symbol test=ite_round(unary(sector,b));
 Theorem proved=discharge_move(logic_weaken(yes,chosen),logic_eq_symmetry(changed),test);
 Theorem kept=discharge_ite_case(proof_refl(equality.y),logic_extract(no,otherwise),false);
 kept=logic_eq_transitive(logic_weaken(no,value),kept);
 Theorem restored=discharge_move(logic_weaken(no,old_row),logic_eq_symmetry(kept),test);
 Theorem cases=logic_from_truth(h,proof_symm(bool_or_complement(gate)));
 Theorem each=logic_or_cases(cases,fol_align_conclusion(proved,point.y),fol_align_conclusion(restored,point.y));
 Theorem all=fol_all_intro(target_rows,logic_curry(each));
 Theorem result=fol_align_conclusion(fol_rewrite_reverse(all,after_meaning),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem typed_part_to_list(DefinitionState *s,Symbol normal,Symbol part,Theorem validity){
 Theorem meaning=exact_value(four_color_finitary_fact(s,"discharge-part-valid-rows",part,Y));
 Theorem definition=opened(normal,part,part);
 Symbol condition=view(get_thm(definition)->f,conditional.Ite).x;
 meaning=chain(fol_equal(condition,get_thm(meaning)->out),meaning);
 return discharge_ite_case_with_round(definition,validity,true,round_discharge_definition(meaning));
}

static Theorem typed_part_identity(DefinitionState *s,Symbol normal,Symbol part,Theorem is_list,Theorem validity){
 Theorem fixed=use(list_truth(s,"to-list-identity",part,Y),is_list);
 Theorem selection=typed_part_to_list(s,normal,part,validity);
 Theorem result=typed_cell_chain(selection,fixed);
 return fol_align_conclusion(result,eq_value(unary(normal,part),part));
}

static Theorem typed_part_conditions(DefinitionState *s,Symbol part,Symbol spec,Theorem checked){
 Symbol good=four_color_part_split_require(s,TS_GOOD),lt=four_color_structure_require(s,SC_LT),
  len=require_list_length(s),nat=require_to_nat(s),g=get_thm(checked)->x,b=context.Bvar0;
 Symbol i=unary(nat,unary(boolean.P0,spec)),size=unary(len,part);
 Theorem definition=opened(good,part,spec);
 ThmBody test=view(get_thm(definition)->f,boolean.And),first=view(test.y,boolean.And),rest=view(first.y,boolean.And);
 Theorem checks=fol_rewrite(checked,ite_round_definition(term(good,part,spec)));
 checks=fol_rewrite(checks,ite_rewrite(definition,proof_refl(boolean.True),proof_refl(boolean.False)));
 checks=fol_rewrite(checks,ite_round_and(test.x,test.y));
 Theorem original=exact_value(four_color_finitary_fact(s,"discharge-part-valid-rows",part,Y));
 Theorem validity=fol_rewrite_reverse(logic_and_left(checks),round_discharge_definition(original));
 Theorem bounds=fol_rewrite(logic_and_right(checks),ite_round_and(first.x,first.y));
 Theorem limit=opened(lt,i,size);
 Theorem inside=fol_rewrite_reverse(logic_and_left(bounds),round_discharge_definition(limit));
 inside=fol_rewrite(inside,limit);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",part,Y));
 Theorem identity=arithmetic_template(s,"to-nat-identity");
 Theorem canonical=use(discharge_template_at(identity,size,Y),natural);
 inside=discharge_move(inside,canonical,set_in(ctx_lift(i),b));
 Theorem sector=logic_and_right(fol_rewrite(logic_and_right(bounds),ite_round_and(rest.x,rest.y)));
 sector=fol_rewrite_reverse(sector,ite_round_definition(rest.y));
 return bool_implications_conjoin(validity,bool_implications_conjoin(inside,sector));
}

static Theorem discharge_typed_split_part_shape(DefinitionState *s,Symbol target){
 const char *const deps[]={"discharge-typed-split-sector-valid","discharge-typed-split-valid-part",
  "part-fit-typed-split-update","discharge-part-valid-rows"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"list-nonempty-valid",X,Y);
 (void)arithmetic_template(s,"to-nat-identity");
 Symbol good=four_color_part_split_require(s,TS_GOOD),sector_good=four_color_part_split_require(s,TS_GOOD_SECTOR),
  split=four_color_part_split_require(s,TS_SPLIT),build=four_color_part_split_require(s,TS_SECTOR_SPLIT),
  valid=four_color_discharge_require(s,DR_VALID),
  at=four_color_structure_require(s,SC_AT),nat=require_to_nat(s),norm=require_to_discharge_part(s),
  list=require_is_list(s),to_list=require_to_list(s),lt=four_color_structure_require(s,SC_LT),
  len=require_list_length(s),p0=boolean.P0,p1=boolean.P1;
 FolOperator ops[]={{good,0,2},{sector_good,0,2},{split,0,2},{build,0,2},{valid,0,1},{at,0,2},{nat,0,1},
  {norm,0,1},{list,0,1},{to_list,0,1},{lt,0,2},{len,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,body=term(split,X,Y),local=unary(p1,Y),i=unary(nat,unary(p0,Y)),selected=term(at,X,i),size=unary(len,X);
 Theorem checked=logic_assume(g);
 Theorem conditions=typed_part_conditions(s,X,Y,checked),bounds=logic_and_right(conditions);
 Theorem inside=logic_and_left(bounds);
 Theorem nonempty=set_member_nonempty(size,i,inside);
 Theorem old_list=use(list_truth(s,"list-nonempty-valid",X,Y),nonempty);
 Theorem old_normal=typed_part_identity(s,norm,X,old_list,logic_and_left(conditions));
 Theorem sector_checked=logic_and_right(bounds);
 Theorem valid_sector=use(four_color_finitary_fact(s,deps[0],selected,local),sector_checked);
 Theorem validity=use(four_color_finitary_fact(s,deps[1],X,Y),bool_implications_conjoin(checked,valid_sector));
 Theorem width=use(four_color_finitary_fact(s,deps[2],X,Y),checked);
 Theorem normalized=typed_part_identity(s,norm,body,logic_and_left(width),validity);
 Theorem answer=bool_implications_conjoin(old_normal,bool_implications_conjoin(validity,normalized));
 Theorem result=fol_align_conclusion(answer,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem discharge_typed_split_retained_part(DefinitionState *s,Symbol target){
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem checked=logic_and_left(logic_assume(goal.x));
 Theorem all=use(four_color_finitary_fact(s,"discharge-typed-split-part-shape",X,Y),checked);
 return fol_align_conclusion(logic_and_right(all),goal.y);
}

static Theorem typed_rounded_and(Theorem first,Theorem second){
 Symbol a=get_thm(first)->out,b=get_thm(second)->out;
 Theorem rounded=proof_congruence(boolean.And,first,second);
 return chain(rounded,proof_symm(ite_round_and(a,b)));
}

static Theorem discharge_typed_check_round(DefinitionState *s,Symbol target,bool sector){
 const char *validation=sector?"discharge-sector-valid-fields":"discharge-part-valid-rows";
 (void)four_color_finitary_fact(s,validation,X,Y);
 if(!sector)(void)four_color_finitary_fact(s,"discharge-typed-split-good-sector-round",X,Y);
 Symbol good=four_color_part_split_require(s,sector?TS_GOOD_SECTOR:TS_GOOD),
  local=four_color_part_split_require(s,TS_GOOD_SECTOR),len=require_list_length(s),
  lt=four_color_structure_require(s,SC_LT),nat=require_to_nat(s),at=four_color_structure_require(s,SC_AT);
 FolOperator ops[]={{good,0,2},{local,0,2},{len,0,1},{lt,0,2},{nat,0,1},{at,0,2},
  {four_color_discharge_require(s,DR_VALID),0,1},{four_color_discharge_require(s,DR_SECTOR_VALID),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem definition=opened(good,X,Y);
 ThmBody tests=view(get_thm(definition)->f,boolean.And);
 Theorem meaning=exact_value(four_color_finitary_fact(s,validation,X,Y));
 meaning=chain(fol_equal(tests.x,get_thm(meaning)->out),meaning);
 Theorem head=round_discharge_definition(meaning),tail;
 if(sector)tail=logic_proposition(tests.y);
 else{
  ThmBody first=view(tests.y,boolean.And),second=view(first.y,boolean.And),child=view(second.y,local);
  Theorem checked=exact_value(four_color_finitary_fact(s,"discharge-typed-split-good-sector-round",child.x,child.y));
  checked=chain(fol_equal(second.y,get_thm(checked)->out),checked);
  checked=chain(checked,ite_round_definition(second.y));
  tail=typed_rounded_and(logic_proposition(first.x),typed_rounded_and(logic_proposition(second.x),checked));
 }
 Theorem rounded=chain(definition,typed_rounded_and(head,tail));
 rounded=chain(rounded,ite_rewrite(proof_symm(definition),proof_refl(boolean.True),proof_refl(boolean.False)));
 rounded=chain(rounded,proof_symm(ite_round_definition(get_thm(definition)->out)));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 rounded=chain(fol_equal(goal.x,get_thm(rounded)->out),rounded);
 rounded=chain(rounded,fol_equal(get_thm(rounded)->f,goal.y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(eq_introduce(rounded));
}

static Theorem discharge_typed_split_opposite(DefinitionState *s,Symbol target){
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol good=four_color_part_split_require(s,TS_GOOD),other=require_typed_split_opposite(s),
  local=four_color_part_split_require(s,TS_GOOD_SECTOR),at=four_color_structure_require(s,SC_AT),
  len=require_list_length(s),valid=four_color_discharge_require(s,DR_VALID),lt=four_color_structure_require(s,SC_LT),
  z=boolean.False,p0=boolean.P0,p1=boolean.P1;
 FolOperator ops[]={{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},
  {other,0,1},{good,0,2},{local,0,2},{lt,0,2},{len,0,1},{valid,0,1},{at,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,2);
 Theorem spec=opened(other,Y,Y);
 Symbol payload=get_thm(spec)->f;
 Theorem field_projection[4],rest=spec;
 for(unsigned i=0;i<4;++i){
  ThmBody pair_fields=view(payload,boolean.Pair);
  Theorem field=proof_diagonal_congruence(p0,rest);
  field_projection[i]=chain(field,fol_equal(get_thm(field)->f,pair_fields.x));
  if(i<3){
   payload=pair_fields.y;
   rest=proof_diagonal_congruence(p1,rest);
  }
 }
 Theorem fourth=field_projection[3];
 Symbol flag=get_thm(fourth)->f;
 ThmBody select=view(flag,conditional.Ite);
 Symbol gate=select.x,two=n.raw[2];
 Theorem one_not_zero=proof_congruence(equality_axioms.Eq,n.literal[1],n.literal[0]);
 one_not_zero=chain(one_not_zero,four_color_ordinal_literal_equal(s,1,0));
 Symbol negated=unary(boolean.Not,gate),b=context.Bvar0;
 Theorem negated_select=chain(logic_proposition(negated),ite_swap(gate,boolean.True,boolean.False));
 const Symbol cases[]={gate,negated};
 const Theorem bits[]={one_not_zero,proof_equation_symm(eq_reflexive(z))};
 Theorem bit_cases[2],size_cases[2];
 for(unsigned i=0;i<2;++i){
  Symbol h=both(boolean.True,cases[i]);
  Theorem decision=logic_extract(h,cases[i]);
  Theorem value=discharge_ite_case(proof_refl(flag),decision,i==0);
  value=fol_object_congruence(value,unary(n.normal,b));
  value=logic_eq_transitive(value,under(h,n.fixed[1-i]));
  Theorem bit=fol_object_congruence(value,eq_value(b,z));
  bit=logic_eq_transitive(bit,under(h,bits[i]));
  Theorem rhs=discharge_ite_case(negated_select,decision,i==0);
  bit_cases[i]=logic_eq_transitive(bit,logic_eq_symmetry(rhs));
  Theorem size=fol_object_congruence(value,term(lt,b,ctx_lift(two)));
  size=logic_eq_transitive(size,under(h,discharge_literal_lt(&n,1-i,2,0,0)));
  size_cases[i]=fol_eq_rewrite_bounded(logic_from_truth(h,proof_refl(boolean.True)),logic_eq_symmetry(size),NULL);
 }
 Theorem bit=c4_case_split(boolean.True,gate,bit_cases[0],bit_cases[1]);
 Theorem size=logic_close(c4_case_split(boolean.True,gate,size_cases[0],size_cases[1]));
 Theorem before=opened(good,X,Y),after=opened(good,X,unary(other,Y));
 Symbol g=get_thm(before)->out;
 Theorem checked=fol_rewrite(logic_assume(g),before);
 ThmBody expected=view(get_thm(after)->f,boolean.And),second_group=view(expected.y,boolean.And),third_group=view(second_group.y,boolean.And);
 Theorem flag_value=proof_diagonal_congruence(n.normal,fourth);
 Theorem high_projection=proof_congruence(lt,flag_value,proof_refl(two));
 Theorem high=fol_rewrite_reverse(logic_from_truth(g,size),high_projection);
 high=fol_align_conclusion(high,third_group.x);
 Theorem same=logic_and_right(checked),tail=logic_and_right(logic_and_right(same));
 Theorem index=proof_diagonal_congruence(n.normal,field_projection[0]);
 Theorem bounded=proof_congruence(lt,index,proof_refl(unary(len,X)));
 Theorem index_good=fol_rewrite_reverse(logic_and_left(same),bounded);
 Theorem selected=proof_congruence(at,proof_refl(X),index);
 Theorem location=proof_congruence(boolean.Pair,field_projection[1],field_projection[2]);
 Theorem local_good=fol_rewrite_reverse(tail,proof_congruence(local,selected,location));
 Theorem terms=bool_implications_conjoin(logic_and_left(checked),
  bool_implications_conjoin(index_good,bool_implications_conjoin(high,local_good)));
 Theorem next=fol_rewrite_reverse(terms,after);
 Theorem bit_projection=proof_congruence(equality_axioms.Eq,flag_value,proof_refl(z));
 bit=fol_rewrite_reverse(bit,proof_congruence(equality_axioms.Eq,bit_projection,proof_refl(negated)));
 Theorem out=bool_implications_conjoin(logic_from_truth(boolean.True,proof_equation(next)),bit);
 out=logic_close(fol_align_conclusion(out,get_thm(opened(target,X,Y))->f));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return out;
}

static Theorem map_discharge_sector_minimum(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-degree-sector-shape","map-degree-sector-reads","map-closed-carrier","map-spoke-face-arity"};
 for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Theorem subset=discharge_set_template(s,"transitive-successor-subset");
 Theorem irreflexive=discharge_set_template(s,"membership-irreflexive");
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol obs=require_map_degree_sector(s),len=require_list_length(s),has=four_color_parts_require(s,PT_CONTAINS),
  at=require_graph_apply(s),edge=require_map_edge(s),face=require_map_face(s),darts=require_map_darts(s),
  closed=require_closed_under(s),map_closed=require_map_closed(s),orbit=require_map_face_orbit(s),
  bounded_at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  card=require_nat_cardinality(s),b=context.Bvar0;
 FolOperator ops[]={{obs,0,2},{len,0,1},{has,0,2},{at,0,2},{edge,0,1},{face,0,1},{darts,0,1},
  {closed,0,2},{map_closed,0,2},{orbit,0,2},{bounded_at,0,2},{lt,0,2},{card,0,1},
  {require_to_list(s),0,1},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,word=term(obs,X,Y),D=unary(darts,X),E=unary(edge,X),F=unary(face,X);
 Theorem given=logic_assume(g),map=logic_and_left(given),minimal=logic_and_left(logic_and_right(given));
 Theorem root=logic_and_right(logic_and_right(given));
 Theorem stable=logic_from_truth(g,four_color_finitary_fact(s,deps[2],X,Y));
 stable=fol_rewrite(stable,opened(map_closed,X,D));
 Theorem along_edge=fol_rewrite(logic_and_left(stable),opened(closed,D,E));
 Theorem along_face=fol_rewrite(logic_and_right(logic_and_right(stable)),opened(closed,D,F));
 Theorem shape=logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y));
 Theorem width=logic_and_right(shape);
 Theorem readings=logic_from_truth(g,four_color_finitary_fact(s,deps[1],X,Y));
 Symbol spoke=term(at,E,Y),current=spoke;
 Theorem current_live=fol_apply_bounded(fol_all_eliminate(along_edge,Y),root,NULL);
 Theorem fits[5];
 for(unsigned i=0;i<5;++i){
  Symbol location=current;
  Theorem live=current_live;
  if(i){
   live=fol_apply_bounded(fol_all_eliminate(along_edge,current),current_live,NULL);
   location=term(at,E,current);
  }
  Symbol arity=term(orbit,X,location),degree=unary(card,arity);
  Theorem natural=logic_from_truth(g,cardinal_truth(s,"nat-cardinality-natural",arity,Y));
  Theorem minimum=use(four_color_finitary_fact(s,deps[3],X,location),
    bool_implications_conjoin(map,bool_implications_conjoin(minimal,live)));
  Theorem free=discharge_free_fit(&n,has,degree,natural,minimum,subset,irreflexive);
  Theorem position=logic_from_truth(g,four_color_ordinal_literal_member(s,i,5));
  position=fol_rewrite_reverse(position,proof_congruence(sets.In,n.literal[i],n.literal[5]));
  position=discharge_move(position,logic_eq_symmetry(width),set_in(ctx_lift(n.raw[i]),b));
  Theorem read=four_color_bounded_value(s,word,n.raw[i],logic_from_truth(g,n.typed[i]),position);
  Theorem amount=i<4?logic_and_left(readings):readings;
  ThmBody endpoint=view(get_thm(amount)->y,equality_axioms.Eq);
  read=fol_align_conclusion(read,eq_value(term(bounded_at,word,n.raw[i]),endpoint.x));
  read=logic_eq_transitive(read,amount);
  read=fol_align_conclusion(read,eq_value(term(bounded_at,word,n.raw[i]),degree));
  Symbol range=term(boolean.Pair,n.raw[5],boolean.False);
  fits[i]=discharge_move(free,logic_eq_symmetry(read),term(has,ctx_lift(range),b));
  if(i<4){
   readings=logic_and_right(readings);
   unsigned steps=i?1:2;
   for(unsigned j=0;j<steps;++j){
    current_live=fol_apply_bounded(fol_all_eliminate(along_face,current),current_live,NULL);
    current=term(at,F,current);
   }
  }
 }
 Theorem result=fits[4];
 for(unsigned i=4;i-->0;)result=bool_implications_conjoin(fits[i],result);
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

typedef struct {
 const DischargeOrdinals *n;
 Symbol has,at,word,range,expected;
 Theorem minimum;
} SelectedSectorDegree;

static Theorem selected_sector_minimum(unsigned field,Theorem index,void *data){
 const SelectedSectorDegree *v=data;
 Symbol g=get_thm(index)->x,b=context.Bvar0;
 Theorem minimum=logic_weaken(g,v->minimum);
 for(unsigned i=0;i<field;++i)minimum=logic_and_right(minimum);
 if(field<4)minimum=logic_and_left(minimum);
 Theorem field_index=logic_eq_transitive(index,under(g,proof_symm(v->n->literal[field])));
 Symbol body=term(v->has,ctx_lift(v->range),term(v->at,ctx_lift(v->word),b));
 Theorem result=discharge_move(minimum,logic_eq_symmetry(field_index),body);
 return fol_align_conclusion(result,v->expected);
}

static Theorem map_discharge_sector_cut(DefinitionState *s,Symbol target){
 const char *const deps[]={"map-discharge-sector-minimum","discharge-typed-split-intervals","degree-range-meet-fits"};
 for(unsigned j=0;j<sizeof deps/sizeof *deps;++j)(void)four_color_finitary_fact(s,deps[j],X,Y);
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),
  .natural=require_natural(s),.succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol obs=require_map_degree_sector(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  meet=four_color_parts_require(s,PT_MEET),has=four_color_parts_require(s,PT_CONTAINS),add=four_color_structure_require(s,SC_ADD),
  p0=boolean.P0,p1=boolean.P1,z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{obs,0,2},{at,0,2},{lt,0,2},{meet,0,2},{has,0,2},{add,0,2},
  {n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,5);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,map=unary(p0,X),anchor=unary(p1,X),i=unary(p0,Y),args=unary(p1,Y),
  cut=unary(p1,args),old_range=unary(p0,args),word=term(obs,map,anchor),degree=term(at,word,i);
 Symbol free=term(boolean.Pair,n.raw[5],z),expected=term(has,free,degree);
 Theorem input=logic_assume(g);
 Theorem minimum=use(four_color_finitary_fact(s,deps[0],map,anchor),logic_and_left(input));
 Theorem inside=fol_rewrite(logic_and_right(input),proof_congruence(sets.In,proof_refl(i),n.literal[5]));
 SelectedSectorDegree selected={.n=&n,.has=has,.at=at,.word=word,.range=free,.expected=expected,.minimum=minimum};
 Theorem fitted=four_color_ordinal_cases(s,i,5,inside,expected,selected_sector_minimum,&selected);
 Theorem lower_test=logic_and_left(fol_rewrite(fitted,opened(has,free,degree)));
 ThmBody compare=view(get_thm(lower_test)->y,boolean.Not);
 ThmBody operands=view(compare.x,lt);
 Theorem floor=proof_diagonal_congruence(n.normal,fol_equal(unary(p0,free),n.raw[5]));
 floor=chain(fol_equal(operands.y,get_thm(floor)->out),chain(floor,n.fixed[5]));
 lower_test=fol_rewrite(lower_test,proof_diagonal_congruence(boolean.Not,
  proof_congruence(lt,proof_refl(operands.x),floor)));
 Theorem bounds=use(four_color_finitary_fact(s,deps[1],cut,degree),lower_test);
 Theorem parts[2]={logic_and_left(bounds),logic_and_right(bounds)},results[2];
 Symbol old=term(has,old_range,degree);
 for(unsigned side=0;side<2;++side){
  ThmBody test=view(get_thm(parts[side])->y,equality_axioms.Eq),mask=view(test.x,has);
  Theorem interval=logic_from_truth(g,four_color_finitary_fact(s,deps[2],term(boolean.Pair,old_range,mask.x),degree));
  Theorem together=fol_object_congruence(parts[side],both(ctx_lift(old),b));
  ThmBody application=view(get_thm(together)->y,equality_axioms.Eq);
  Symbol from=view(get_thm(interval)->y,equality_axioms.Eq).x;
  interval=fol_align_conclusion(interval,eq_value(from,application.x));
  results[side]=logic_eq_transitive(interval,together);
 }
 Theorem result=fol_align_conclusion(bool_implications_conjoin(results[0],results[1]),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

#include "discharge-typed-raw-fit.inc"
#include "discharge-typed-sector-fit.inc"
#include "discharge-typed-promotion.inc"
#include "discharge-typed-part-fit.inc"
