/* Kernel equality between the native sum and the sum of the two
 * natural inputs. Each input carries its own typing evidence. */
static Theorem typed_add_naturals(const DischargeOrdinals *n,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem result=use(four_color_add_natural(n->s,a,b),na);
 Theorem fixed=use(proof_equation(proof_template_instantiate(n->identity,b,Y)),nb);
 Theorem cast=fol_object_congruence(fixed,term(n->integer,ctx_lift(a),context.Bvar0));
 return typed_cell_chain(result,cast);
}

static Theorem typed_integer_step(const DischargeOrdinals *n,unsigned base,bool twice){
 unsigned count=twice?2:1;
 Symbol a=n->raw[base],b=n->raw[count],g=boolean.True;
 Theorem sum=typed_add_naturals(n,a,b,logic_from_truth(g,n->typed[base]),logic_from_truth(g,n->typed[count]));
 Theorem native=twice?native_plus_two(n,base):native_plus_one(n,base);
 return exact_value(logic_close(typed_cell_chain(logic_eq_symmetry(sum),under(g,native))));
}

static Theorem typed_ordinal_order(const DischargeOrdinals *n,Symbol lt,unsigned index,Symbol raw,Theorem order,bool lower){
 Symbol normalized=unary(n->normal,raw);
 Theorem law=exact_value(four_color_finitary_fact(n->s,"degree-range-cut-order",raw,n->raw[index]));
 Symbol boundary=term(lt,normalized,n->raw[index+1]);
 Theorem original=proof_congruence(lt,n->fixed[index],proof_refl(normalized));
 Theorem fixed=chain(chain(fol_equal(boundary,get_thm(law)->out),law),proof_diagonal_congruence(boolean.Not,original));
 if(!lower)return fol_rewrite_reverse(order,fixed);
 Theorem negate=proof_diagonal_congruence(boolean.Not,fixed);
 Symbol comparison=term(lt,n->raw[index],normalized);
 negate=chain(negate,proof_equation_symm(proof_instantiate(boolean.involution,comparison,Y)));
 return fol_rewrite(order,negate);
}

static Theorem discharge_typed_promotion_range(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"degree-range-cut-order",X,Y);
 (void)four_color_finitary_fact(s,"structure-subtract-remainder",X,Y);
 (void)four_color_add_natural(s,X,Y);
 Theorem closed=arithmetic_template(s,"to-nat-closed"),assoc=arithmetic_template(s,"int-add-assoc"),
  translation=arithmetic_template(s,"natural-add-membership"),zero_right=arithmetic_template(s,"int-add-zero-right"),
  int_nat=arithmetic_template(s,"int-natural"),int_ident=arithmetic_template(s,"to-int-identity"),
  asymmetric=discharge_set_template(s,"membership-asymmetric");
 DischargeOrdinals n={.s=s,.native=four_color_structure_require(s,SC_ADD),.integer=require_integer_add(s),
  .normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity"),.commute=arithmetic_template(s,"int-add-comm")};
 Symbol sub=four_color_structure_require(s,SC_SUB),lt=four_color_structure_require(s,SC_LT),p0=boolean.P0,p1=boolean.P1,
  add=n.integer,z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{sub,0,2},{lt,0,2},{add,0,2},{n.native,0,2},{n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1},
  {require_to_int(s),0,1},{require_integer(s),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,9);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,lo_raw=unary(p0,X),lo=unary(n.normal,lo_raw),five=n.raw[5],six=n.raw[6],
  four=n.raw[4],nine=n.raw[9],one=n.raw[1],rank=term(sub,lo,five);
 Theorem input=logic_assume(g),lower=logic_and_left(input),rest=logic_and_right(input),upper=logic_and_left(rest);
 Theorem lo_nat=logic_from_truth(g,discharge_template_at(closed,lo_raw,Y)),
  five_nat=logic_from_truth(g,n.typed[5]),one_nat=logic_from_truth(g,n.typed[1]),six_nat=logic_from_truth(g,n.typed[6]);
 Theorem lo_fixed=use(discharge_template_at(n.identity,lo,Y),lo_nat);
 Theorem greater=typed_ordinal_order(&n,lt,5,lo_raw,lower,true);
 Theorem less=typed_ordinal_order(&n,lt,8,lo_raw,upper,false);
 greater=fol_rewrite(greater,opened(lt,five,lo));
 greater=discharge_move(greater,lo_fixed,set_in(ctx_lift(five),b));
 less=fol_rewrite(less,opened(lt,lo,nine));
 less=fol_rewrite(less,proof_congruence(sets.In,proof_refl(lo),n.fixed[9]));
 Symbol in=set_in(five,lo),out=set_in(lo,five);
 Theorem one_order=logic_from_truth(g,discharge_template_at(asymmetric,five,lo));
 const Symbol atoms[]={in,out};
 Theorem opposite=boolean_tautology(term(boolean.Impl,both(unary(boolean.Not,both(in,out)),in),unary(boolean.Not,out)),2,atoms);
 Theorem not_below=use(opposite,bool_implications_conjoin(one_order,fol_align_conclusion(greater,in)));
 Theorem difference=use(four_color_finitary_fact(s,"structure-subtract-remainder",lo,five),
  bool_implications_conjoin(bool_implications_conjoin(lo_nat,five_nat),not_below));
 Theorem rank_nat=logic_and_left(difference),decompose=logic_and_right(difference);
 Theorem base=typed_add_naturals(&n,five,rank,five_nat,rank_nat);
 Theorem lower_end=typed_cell_chain(decompose,logic_eq_symmetry(base));

 Theorem five_integer=use(discharge_template_at(int_nat,five,Y),five_nat);
 Theorem integer=use(discharge_template_at(int_ident,five,Y),five_integer);
 Theorem plus_zero=typed_cell_chain(under(g,exact_value(discharge_template_at(zero_right,five,Y))),integer);
 Theorem zero_rank=discharge_move(greater,decompose,set_in(ctx_lift(five),b));
 zero_rank=discharge_move(zero_rank,logic_eq_symmetry(plus_zero),set_in(b,ctx_lift(term(add,five,rank))));
 Theorem nz=logic_from_truth(g,n.typed[0]);
 Theorem shift=use(discharge_template_at(translation,term(boolean.Pair,z,rank),five),
  bool_implications_conjoin(bool_implications_conjoin(nz,rank_nat),five_nat));
 zero_rank=fol_eq_rewrite_bounded(zero_rank,shift,NULL);

 Theorem four_sum=typed_integer_step(&n,2,true);
 Theorem five_four=proof_congruence(add,proof_refl(five),proof_symm(four_sum));
 Theorem split=exact_value(discharge_template_at(assoc,term(boolean.Pair,five,n.raw[2]),n.raw[2]));
 five_four=chain(five_four,proof_symm(split));
 five_four=chain(five_four,proof_congruence(add,typed_integer_step(&n,5,true),proof_refl(n.raw[2])));
 five_four=chain(five_four,typed_integer_step(&n,7,true));
 Theorem rank_max=discharge_move(less,decompose,set_in(b,ctx_lift(nine)));
 rank_max=discharge_move(rank_max,under(g,proof_symm(five_four)),set_in(ctx_lift(term(add,five,rank)),b));
 Theorem nf=logic_from_truth(g,n.typed[4]);
 shift=use(discharge_template_at(translation,term(boolean.Pair,rank,four),five),
  bool_implications_conjoin(bool_implications_conjoin(rank_nat,nf),five_nat));
 rank_max=fol_eq_rewrite_bounded(rank_max,shift,NULL);

 Theorem high_end=typed_add_naturals(&n,six,rank,six_nat,rank_nat);
 Theorem six_sum=chain(exact_value(discharge_template_at(n.commute,one,five)),typed_integer_step(&n,5,false));
 Theorem regroup=proof_congruence(add,proof_symm(six_sum),proof_refl(rank));
 regroup=chain(regroup,exact_value(discharge_template_at(assoc,term(boolean.Pair,one,five),rank)));
 high_end=typed_cell_chain(high_end,under(g,regroup));
 Theorem replace=fol_object_congruence(logic_eq_symmetry(decompose),term(add,ctx_lift(one),b));
 high_end=typed_cell_chain(high_end,replace);
 high_end=typed_cell_chain(high_end,under(g,exact_value(discharge_template_at(n.commute,one,lo))));
 Theorem checked=typed_cell_chain(logic_and_right(rest),typed_add_naturals(&n,lo,one,lo_nat,one_nat));
 high_end=typed_cell_chain(checked,logic_eq_symmetry(high_end));
 Theorem endpoints=bool_implications_conjoin(lower_end,high_end);
 Theorem result=bool_implications_conjoin(rank_nat,bool_implications_conjoin(zero_rank,bool_implications_conjoin(rank_max,endpoints)));
 result=fol_align_conclusion(result,goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem typed_exclude_low_location(const DischargeOrdinals *n,Symbol lt,Symbol loc,unsigned i,Theorem large){
 Symbol g=get_thm(large)->x,k=n->raw[i],b=context.Bvar0,two=n->raw[2];
 Symbol same=eq_value(loc,k),h=both(g,same);
 Theorem exact=opened(lt,k,two);
 Theorem member=proof_congruence(sets.In,n->literal[i],chain(n->fixed[2],n->literal[2]));
 Theorem small=logic_from_truth(h,four_color_ordinal_literal_member(n->s,i,2));
 small=fol_rewrite_reverse(small,chain(exact,member));
 small=discharge_move(small,logic_eq_symmetry(logic_extract(h,same)),term(lt,b,ctx_lift(two)));
 Theorem contradiction=logic_contradiction(small,fol_align_conclusion(logic_weaken(h,large),unary(boolean.Not,get_thm(small)->y)),
  boolean.False);
 return discharge_reject(contradiction,same);
}

static Theorem typed_spoke_same(const DischargeOrdinals *n,Symbol same,Symbol spoke,Symbol target,Theorem endpoints,Theorem idempotent){
 Symbol g=get_thm(endpoints)->x,b=context.Bvar0,pair_parts[]={boolean.P0,boolean.P1};
 ThmBody pair=view(target,boolean.Pair);
 Symbol targets[]={pair.x,pair.y};
 Theorem requirements[]={logic_and_left(endpoints),logic_and_right(endpoints)},normalized[2];
 for(unsigned i=0;i<2;++i){
  Symbol raw=unary(pair_parts[i],spoke);
  Theorem fixed=exact_value(discharge_template_at(idempotent,raw,Y));
  Theorem equality=fol_object_congruence(requirements[i],unary(n->normal,b));
  equality=typed_cell_chain(under(g,proof_symm(fixed)),equality);
  Theorem projection=fol_equal(unary(pair_parts[i],target),targets[i]);
  projection=proof_diagonal_congruence(n->normal,projection);
  normalized[i]=typed_cell_chain(equality,under(g,proof_symm(projection)));
 }
 Theorem tests=bool_implications_conjoin(normalized[0],normalized[1]);
 return fol_rewrite_reverse(tests,opened(same,spoke,target));
}

static Theorem discharge_typed_promotion_location(DefinitionState *s,Symbol target){
 (void)four_color_finitary_fact(s,"discharge-sector-valid-fields",X,Y);
 (void)four_color_finitary_fact(s,"discharge-typed-promotion-range",X,Y);
 Theorem idempotent=arithmetic_template(s,"to-nat-idempotent");
 DischargeOrdinals n={.s=s,.normal=require_to_nat(s),.next=require_natural_successor(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 Symbol good=four_color_part_split_require(s,TS_GOOD_SECTOR),tag=four_color_part_split_require(s,TS_TAG),
  sector=four_color_discharge_require(s,DR_SECTOR_VALID),lt=four_color_structure_require(s,SC_LT),
  add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),at=four_color_structure_require(s,SC_AT),
  same=four_color_parts_require(s,PT_SAME),p0=boolean.P0,p1=boolean.P1,z=boolean.False,b=context.Bvar0;
 FolOperator ops[]={{good,0,2},{tag,0,2},{sector,0,1},{lt,0,2},{add,0,2},{sub,0,2},{at,0,2},{same,0,2},
  {n.normal,0,1},{n.next,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,6);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,raw_loc=unary(p0,Y),loc=unary(n.normal,raw_loc),old_tag=unary(n.normal,unary(p0,X)),
  two=n.raw[2],spoke=term(at,unary(p1,X),z),rank=term(sub,unary(n.normal,unary(p0,spoke)),n.raw[5]);
 Theorem given=logic_assume(g),promote=logic_and_right(given),plain=logic_and_left(promote),large=logic_and_right(promote);
 Theorem checked=typed_good_sector_fields(s,good,X,Y,logic_and_left(given));
 Theorem available=logic_and_left(logic_and_right(logic_and_right(checked)));
 Theorem off_spoke=typed_exclude_low_location(&n,lt,loc,0,large);
 Theorem off_hat=typed_exclude_low_location(&n,lt,loc,1,large);
 Symbol test=get_thm(available)->y;
 Theorem fans=discharge_ite_case(proof_refl(test),off_spoke,false);
 Symbol nested=view(get_thm(fans)->y,equality_axioms.Eq).y;
 Theorem choose_fan=discharge_ite_case(proof_refl(nested),off_hat,false);
 fans=typed_cell_chain(fans,choose_fan);
 available=fol_eq_rewrite_bounded(available,fans,NULL);
 Theorem exact=logic_and_left(available);
 ThmBody choices=view(get_thm(exact)->y,boolean.Or),negation=view(choices.x,boolean.Not);
 const Symbol atoms[]={negation.x,choices.y};
 Theorem expand=boolean_tautology(term(boolean.Impl,both(get_thm(exact)->y,negation.x),choices.y),2,atoms);
 exact=use(expand,bool_implications_conjoin(exact,fol_align_conclusion(plain,negation.x)));
 Theorem degrees=use(four_color_finitary_fact(s,"discharge-typed-promotion-range",spoke,Y),exact);
 Theorem natural=logic_and_left(degrees),positive=logic_and_left(logic_and_right(degrees));
 Theorem rest=logic_and_right(logic_and_right(degrees)),rank_bound=logic_and_left(rest);
 Theorem rank_type=bool_implications_conjoin(natural,bool_implications_conjoin(positive,rank_bound));
 Symbol exact_range=term(boolean.Pair,term(add,n.raw[5],rank),term(add,n.raw[6],rank));
 Theorem spoke_ok=typed_spoke_same(&n,same,spoke,exact_range,logic_and_right(rest),idempotent);

 Theorem promoted=discharge_ite_case(opened(tag,X,raw_loc),promote,true);
 Theorem id=exact_value(discharge_template_at(idempotent,raw_loc,Y));
 Theorem comparison=proof_diagonal_congruence(boolean.Not,proof_congruence(lt,id,proof_refl(two)));
 Theorem input=proof_congruence(boolean.And,proof_refl(eq_value(old_tag,z)),comparison);
 Theorem normalized=discharge_ite_case(opened(tag,X,loc),fol_rewrite_reverse(promote,input),true);
 Symbol active=term(lt,ctx_lift(loc),term(add,b,ctx_lift(two)));
 Theorem fan=discharge_move(logic_and_right(available),normalized,active);
 Theorem facts=bool_implications_conjoin(fan,bool_implications_conjoin(spoke_ok,off_spoke));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(promoted,bool_implications_conjoin(rank_type,facts)),goal.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
