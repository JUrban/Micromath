static Theorem impossible_value(Theorem contradiction,Symbol result){
 Symbol guard=get_thm(contradiction)->x;
 Theorem rule=boolean_tautology(term(boolean.Impl,boolean.False,result),1,&result);
 return apply(logic_from_truth(guard,rule),contradiction);
}
static Theorem match_hub_natural(DefinitionState *s,Symbol target){
 (void)arithmetic(s,"to-nat-member-natural",X,Y);
 Symbol check=four_color_quiz_match_require(s,QM_CHECK),lt=four_color_structure_require(s,SC_LT),
   hub=p0(p1(X)),nat=require_natural(s),norm=require_to_nat(s);
 FolOperator ops[]={{check,0,1},{lt,0,2},{nat,0,1},{norm,0,1}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem checked=fol_rewrite(logic_assume(rule.x),opened(check,X,X));
 Theorem positive=logic_and_left(checked);
 ThmBody comparison=view(get_thm(positive)->y,lt);
 Theorem member=fol_rewrite(positive,opened(lt,comparison.x,comparison.y));
 Theorem natural=apply(logic_from_truth(rule.x,arithmetic(s,"to-nat-member-natural",hub,comparison.x)),member);
 natural=fol_align_conclusion(natural,rule.y);
 fol_operators_end(scopes,4);return natural;
}

/* Static equality from the selected branch, with the original test kept as
 * the local guard. This does not need normalization of either branch value. */
static Theorem selected_equation_with_round(Theorem definition,Theorem test,bool yes,Theorem round){
 ThmBody ite_view=view(get_thm(definition)->f,conditional.Ite);
 ThmBody choices=view(ite_view.y,boolean.Pair);
 Symbol c=ite_view.x,lo=choices.x,hi=choices.y,gate=yes?c:unary(boolean.Not,c);
 Symbol selected_value=yes?lo:hi;
 Theorem reduction;
 if(yes)reduction=proof_trans(ite_same_then(c,lo,hi,lo),ite_diagonal(c,lo));
 else{
  reduction=ite_rewrite(proof_refl(gate),proof_symm(ite_swap(c,hi,lo)),proof_refl(hi));
  reduction=proof_trans(reduction,ite_same_then(gate,hi,lo,hi));
  reduction=proof_trans(reduction,ite_diagonal(gate,hi));
 }
 ConditionalEquation selection=conditional_selection(gate,ite_view.out,selected_value,reduction);
 selection.condition=get_thm(test)->x;selection.support=test;
 Theorem equality=round?conditional_predicate_with_round(selection,round):conditional_predicate(selection);
 return logic_eq_transitive(under(selection.condition,definition),equality);
}
static Theorem selected_equation(Theorem definition,Theorem test,bool yes){
 return selected_equation_with_round(definition,test,yes,0);
}

static Theorem quiz_exact_arity(DefinitionState *s,Symbol target){
 const char *arith[]={"to-nat-member-natural","to-nat-identity","to-nat-idempotent"};
 for(unsigned i=0;i<3;++i)(void)arithmetic(s,arith[i],X,Y);
 const char *set[]={"nat-zero","nat-successor","successor-membership","successor-nonzero"};
 for(unsigned i=0;i<4;++i)(void)prefix_set_law(s,set[i],X,Y);
 Prefix p={.s=s,.nat=require_natural(s),.normal=require_to_nat(s),
   .next=require_natural_successor(s),.succ=require_successor(s)};
 Symbol arity=four_color_quiz_match_require(s,QM_ARITY),has=four_color_parts_require(s,PT_CONTAINS),
   lt=four_color_structure_require(s,SC_LT),zero=boolean.False,i=context.Bvar0;
 FolOperator ops[]={{p.nat,0,1},{p.normal,0,1},{p.next,0,1},{p.succ,0,1},{arity,0,1},{has,0,2},{lt,0,2}};
 FolFold scopes[7];fol_operators_begin(scopes,7,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,lo=p0(X),hi=p1(X),next=unary(p.next,lo),ord=unary(p.succ,lo),measure=unary(arity,X);
 Theorem input=logic_assume(g),order=logic_and_right(input),positive=logic_and_left(order);
 positive=fol_rewrite(positive,opened(lt,zero,measure));
 Theorem measure_nat=apply(logic_from_truth(g,arithmetic(s,"to-nat-member-natural",measure,zero)),positive);
 Theorem definition=opened(arity,X,X);
 Symbol test=view(get_thm(definition)->f,conditional.Ite).x,neg_test=unary(boolean.Not,test);
 Symbol bad=both(g,neg_test),good=both(g,test);
 Theorem none=selected_equation(definition,logic_and_right(logic_assume(bad)),false);
 Theorem empty=index_rewrite(logic_weaken(bad,positive),none,set_in(zero,unary(p.normal,i)));
 Theorem zero_nat=logic_from_truth(bad,prefix_set_law(s,"nat-zero",X,Y));
 empty=index_rewrite(empty,normalized(&p,zero,zero_nat),set_in(zero,i));
 Theorem missing=impossible_value(fol_rewrite(empty,set_empty(zero)),rule.y);

 Theorem exact=selected_equation(definition,logic_and_right(logic_assume(good)),true);
 Theorem lo_nat=index_rewrite(logic_weaken(good,measure_nat),exact,unary(p.nat,i));
 Theorem lo_norm=normalized(&p,lo,lo_nat),degree_norm=normalized(&p,Y,logic_weaken(good,logic_and_left(input)));
 Theorem ord_nat=apply(logic_from_truth(good,prefix_set_law(s,"nat-successor",lo,Y)),lo_nat);
 Theorem ord_norm=normalized(&p,ord,ord_nat);
 Theorem successor=logic_eq_transitive(under(good,opened(p.next,lo,lo)),fol_object_congruence(lo_norm,unary(p.succ,i)));
 Theorem upper_endpoint=fol_align_conclusion(logic_and_right(logic_assume(good)),eq_value(hi,next));
 upper_endpoint=logic_eq_transitive(upper_endpoint,successor);
 Theorem hi_norm=logic_eq_transitive(fol_object_congruence(upper_endpoint,unary(p.normal,i)),ord_norm);
 Symbol loi=unary(p.normal,lo),hii=unary(p.normal,hi),value=unary(p.normal,Y);

 Theorem fit=fol_rewrite(logic_weaken(good,logic_and_right(order)),opened(has,X,Y));
 Theorem lower=fol_rewrite(logic_and_left(fit),proof_diagonal_congruence(boolean.Not,opened(lt,value,loi)));
 Theorem nested_lo=logic_eq_transitive(logic_from_truth(good,arithmetic(s,"to-nat-idempotent",lo,Y)),lo_norm);
 lower=index_rewrite(lower,nested_lo,unary(boolean.Not,set_in(ctx_lift(value),i)));
 lower=index_rewrite(lower,degree_norm,unary(boolean.Not,set_in(i,ctx_lift(lo))));

 Theorem upper=fol_rewrite(logic_and_right(fit),proof_congruence(boolean.Or,proof_refl(eq_value(hii,zero)),opened(lt,value,hii)));
 Symbol infinite=eq_value(ord,zero);
 upper=index_rewrite(upper,hi_norm,term(boolean.Or,eq_value(i,zero),set_in(ctx_lift(value),unary(p.normal,i))));
 upper=index_rewrite(upper,degree_norm,term(boolean.Or,ctx_lift(infinite),set_in(i,ctx_lift(unary(p.normal,ord)))));
 upper=index_rewrite(upper,ord_norm,term(boolean.Or,ctx_lift(infinite),set_in(ctx_lift(Y),i)));
 ThmBody up=view(get_thm(upper)->y,boolean.Or);
 Symbol h=both(good,up.x),k=both(good,up.y),in_successor=set_in(Y,ord);
 Theorem not_infinite=logic_from_truth(h,prefix_set_law(s,"successor-nonzero",lo,Y));
 Theorem invalid_end=logic_contradiction(logic_and_right(logic_assume(h)),not_infinite,in_successor);
 Theorem bounded=logic_or_cases(upper,invalid_end,logic_and_right(logic_assume(k)));
 Theorem comparison=logic_eq_rewrite(bounded,logic_from_truth(good,prefix_set_law(s,"successor-membership",lo,Y)));
 ThmBody arms=view(get_thm(comparison)->y,boolean.Or);
 Symbol under_lo=both(good,arms.x),at_lo=both(good,arms.y),eq_lo=eq_value(Y,lo);
 Theorem too_small=logic_contradiction(logic_and_right(logic_assume(under_lo)),logic_weaken(under_lo,lower),eq_lo);
 Theorem same=logic_or_cases(comparison,too_small,logic_and_right(logic_assume(at_lo)));
 Theorem agreed=logic_eq_transitive(same,logic_eq_symmetry(exact));
 agreed=fol_align_conclusion(agreed,rule.y);
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(test)));
 Theorem result=logic_or_cases(cases,agreed,missing);
 fol_operators_end(scopes,7);return result;
}

static Theorem sector_slot(Theorem reads,unsigned slot){
 for(unsigned i=0;i<slot;++i)reads=logic_and_right(reads);
 return slot==4?reads:logic_and_left(reads);
}
typedef struct {
 DefinitionState *s;
 Symbol at,word,next,card,nat;
 Theorem reads;
} SlotTypes;
static Theorem slot_natural(unsigned slot,Theorem coordinate,void *data){
 const SlotTypes *w=data;
 Symbol g=get_thm(coordinate)->x,b=context.Bvar0;
 Theorem read=logic_weaken(g,sector_slot(w->reads,slot));
 Symbol value=view(get_thm(read)->y,equality_axioms.Eq).y;
 Theorem arity=logic_from_truth(g,cardinal_truth(w->s,"nat-cardinality-natural",view(value,w->card).x,Y));
 Theorem typed=index_rewrite(arity,logic_eq_symmetry(read),unary(w->nat,b));
 Theorem raw=under(g,successor_numeral(w->s,w->next,slot));
 raw=logic_eq_transitive(raw,logic_eq_symmetry(coordinate));
 return index_rewrite(typed,raw,unary(w->nat,term(w->at,ctx_lift(w->word),b)));
}

static Theorem cell_arity(DefinitionState *s,Symbol target){
 const char *deps[]={"map-degree-cell-fits","map-degree-sector-reads","map-degree-quiz-exact-arity"};
 for(unsigned i=0;i<3;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
 Symbol cycle=require_map_face_cycle(s),at=require_graph_apply(s),normal=require_to_list(s),
   sector=require_map_degree_sector(s),card=require_nat_cardinality(s),nat=require_natural(s),
   next=require_natural_successor(s),orbit=require_map_face_orbit(s),
   cell=four_color_quiz_match_require(s,QM_CELL),arity=four_color_quiz_match_require(s,QM_ARITY),
   has=four_color_parts_require(s,PT_CONTAINS),lt=four_color_structure_require(s,SC_LT);
 FolOperator ops[]={{cycle,0,2},{at,0,2},{normal,0,1},{sector,0,2},{card,0,1},{nat,0,1},
   {next,0,1},{orbit,0,2},{cell,0,2},{arity,0,1},{has,0,2},{lt,0,2}};
 FolFold scopes[12];fol_operators_begin(scopes,12,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,coords=p1(X),k=p1(coords),map=p0(p0(X)),anchor=p1(p0(X)),
   here=term(at,unary(normal,term(cycle,map,anchor)),p0(coords));
 Symbol word=unary(normal,term(sector,map,here)),range=term(cell,coords,Y);
 Theorem input=logic_assume(g),fit_guard=logic_and_left(input),positive=logic_and_right(input);
 Theorem within=logic_and_right(logic_and_right(logic_and_right(logic_and_right(fit_guard))));
 Theorem five=successor_numeral(s,next,5);
 within=fol_rewrite(within,proof_congruence(sets.In,proof_refl(k),five));
 SlotTypes words={s,at,word,next,card,nat,
   logic_from_truth(g,four_color_finitary_fact(s,deps[1],map,here))};
 Symbol value=term(at,word,k);
 Theorem type=four_color_ordinal_cases(s,k,5,within,unary(nat,value),slot_natural,&words);
 Theorem fits=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[0],X,Y)),fit_guard);
 Theorem result=apply(logic_from_truth(g,four_color_finitary_fact(s,deps[2],range,value)),
   bool_implications_conjoin(type,bool_implications_conjoin(positive,fits)));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(scopes,12);return result;
}
