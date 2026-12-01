typedef struct {
 const DischargeOrdinals *n;
 Symbol lt,goal;
 Theorem irreflexive,asymmetric;
 bool upper;
} ComparisonOrder;

static Theorem comparison_order_case(unsigned code,Theorem at,void *request){
 const ComparisonOrder *v=request;
 const DischargeOrdinals *n=v->n;
 Symbol g=get_thm(at)->x,b=context.Bvar0,two=n->raw[2],z=boolean.False;
 Theorem raw=typed_cell_chain(at,under(g,proof_symm(n->literal[code])));
 Symbol body=v->upper?term(v->lt,ctx_lift(two),b):term(v->lt,b,ctx_lift(two));
 Theorem test=fol_object_congruence(raw,body);
 Theorem literal=discharge_literal_lt(n,v->upper?2:code,v->upper?code:2,v->irreflexive,v->asymmetric);
 test=typed_cell_chain(test,under(g,literal));
 if(v->upper){
  Theorem no=logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,z))));
  no=discharge_move(no,logic_eq_symmetry(test),unary(boolean.Not,b));
  return fol_align_conclusion(no,v->goal);
 }
 ThmBody aim=view(v->goal,boolean.Impl);
 Symbol h=both(g,aim.x);
 Theorem value;
 if(code==2)value=logic_weaken(h,raw);
 else{
  test=fol_object_congruence(logic_weaken(h,test),unary(boolean.Not,b));
  test=typed_cell_chain(test,under(h,bool_evaluate(unary(boolean.Not,boolean.True))));
  value=fol_eq_rewrite_bounded(logic_extract(h,aim.x),test,NULL);
  value=use(boolean_tautology(term(boolean.Impl,z,aim.y),1,&aim.y),value);
 }
 return logic_curry(fol_align_conclusion(value,aim.y));
}

static Theorem comparison_minimum(DefinitionState *s,Symbol target){
 DischargeOrdinals n={.s=s,.next=require_natural_successor(s),.normal=require_to_nat(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol lt=four_color_structure_require(s,SC_LT),b=context.Bvar0,z=boolean.False;
 Theorem irreflexive=discharge_set_template(s,"membership-irreflexive"),asymmetric=discharge_set_template(s,"membership-asymmetric");
 FolOperator ops[]={{lt,0,2},{n.next,0,1},{n.normal,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,3);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl),claims=view(goal.y,boolean.And),test=view(claims.y,boolean.Impl);
 Symbol g=goal.x,two=n.raw[2],three=n.raw[3],gate=term(lt,X,Y),off=unary(boolean.Not,gate),minimum=ite(gate,X,Y);
 Symbol guards[]={both(g,gate),both(g,off)},conditions[]={gate,off};
 Theorem premise=logic_assume(g),within[]={logic_and_left(premise),logic_and_right(premise)},selections[2],bounds[2];
 Theorem meaning=round_discharge_definition(opened(lt,X,Y));
 Theorem negated=chain(proof_diagonal_congruence(boolean.Not,meaning),proof_symm(ite_round_not(gate)));
 Theorem rounding[]={meaning,negated};
 for(unsigned side=0;side<2;++side){
  Symbol h=guards[side];
  selections[side]=discharge_ite_case_with_round(proof_refl(minimum),logic_extract(h,conditions[side]),side==0,rounding[side]);
  bounds[side]=discharge_move(logic_weaken(h,within[side]),logic_eq_symmetry(selections[side]),set_in(b,ctx_lift(three)));
 }
 Theorem bound=c4_case_split(g,gate,bounds[0],bounds[1]);
 Symbol good=both(g,test.x),as_left=both(good,gate),as_right=both(good,off);
 Theorem test_on=logic_extract(good,test.x);
 Theorem selected_left=discharge_ite_case_with_round(proof_refl(minimum),logic_extract(as_left,gate),true,rounding[0]);
 Theorem selected_right=discharge_ite_case_with_round(proof_refl(minimum),logic_extract(as_right,off),false,rounding[1]);
 Theorem first=typed_cell_chain(logic_eq_symmetry(selected_left),logic_weaken(as_left,test_on));
 Theorem second=typed_cell_chain(logic_eq_symmetry(selected_right),logic_weaken(as_right,test_on));
 Symbol low=unary(boolean.Not,term(lt,two,Y)),high=term(boolean.Impl,unary(boolean.Not,term(lt,X,two)),eq_value(X,two));
 ComparisonOrder upper={.n=&n,.lt=lt,.goal=low,.irreflexive=irreflexive,.asymmetric=asymmetric,.upper=true};
 ComparisonOrder lower={.n=&n,.lt=lt,.goal=high,.irreflexive=irreflexive,.asymmetric=asymmetric};
 Theorem space=proof_congruence(sets.In,proof_refl(Y),n.literal[3]);
 Theorem y_range=fol_rewrite(logic_weaken(as_left,within[1]),space);
 Theorem not_above=four_color_ordinal_cases(s,Y,3,y_range,low,comparison_order_case,&upper);
 Theorem impossible=discharge_move(logic_extract(as_left,gate),first,term(lt,b,ctx_lift(Y)));
 Theorem left=logic_contradiction(impossible,not_above,test.y);
 space=proof_congruence(sets.In,proof_refl(X),n.literal[3]);
 Theorem x_range=fol_rewrite(logic_weaken(as_right,within[0]),space);
 Theorem must_be_two=four_color_ordinal_cases(s,X,3,x_range,high,comparison_order_case,&lower);
 Theorem no_less=discharge_move(logic_extract(as_right,off),second,unary(boolean.Not,term(lt,ctx_lift(X),b)));
 Theorem exact=fol_apply_bounded(must_be_two,no_less,NULL);
 Theorem right=fol_align_conclusion(bool_implications_conjoin(exact,second),test.y);
 Theorem codes=logic_curry(c4_case_split(good,gate,left,right));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(bound,codes),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
