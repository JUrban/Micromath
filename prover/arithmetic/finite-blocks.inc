/* A finite product of natural numbers is a union of consecutive blocks.
 * The witness keeps the block and the offset in one paired quantifier. */
static Symbol product_block_position(Symbol width,Symbol blocks,Symbol index){
 Symbol b=context.Bvar0,row=un(boolean.P0,b),column=un(boolean.P1,b);
 Symbol mul=require_integer_nat_mul(state),add=require_integer_add(state);
 Symbol range=and(set_in(row,ctx_lift(blocks)),set_in(column,ctx_lift(width)));
 Symbol value=term(add,term(mul,ctx_lift(width),row),column);
 return quant_exists_and(range,eq_value(ctx_lift(index),value));
}
static Symbol product_block_property(Symbol width,Symbol blocks,Symbol index){
 Symbol product=term(require_integer_nat_mul(state),width,blocks);
 return and(un(nat,product),term(boolean.Impl,set_in(index,product),product_block_position(width,blocks,index)));
}
static Theorem product_successor_membership(Symbol n,Symbol i){
 Theorem law=proof_equation(set_law("successor-membership",n,i));
 ThmBody eq=app(get_thm(law)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(law,equality_axioms.Eq,eq.x,eq.y));
}
static Theorem product_block_grow(Symbol n,Symbol i,Theorem earlier){
 Symbol suffix=eq_value(i,n);
 Theorem either=logic_or_intro(earlier,suffix,false);
 return fol_rewrite_reverse(either,product_successor_membership(n,i));
}
static Theorem product_block_step(Symbol n,Theorem number,Theorem hypothesis){
 Symbol w=un(boolean.P0,X),mul=require_integer_nat_mul(state),add=require_integer_add(state),b=context.Bvar0;
 Symbol sn=un(require_successor(state),n),p=term(mul,w,n),next=term(mul,w,sn),sum=term(add,p,w);
 Symbol parent=get_thm(number)->x,test=un(nat,w),g=and(parent,test);
 Theorem width=logic_and_right(logic_assume(g));
 Theorem old=interval_apply(logic_weaken(g,hypothesis),width);
 old=interval_match(old,product_block_property(w,n,Y));
 Theorem product=logic_and_left(old);
 Theorem interval=interval_apply(interval_law(g,"natural-add-interval",p,w),bool_implications_conjoin(product,width));
 Theorem expected=interval_match(interval,interval_property(p,w));
 Theorem normal=interval_apply(interval_law(g,"to-nat-identity",n,Y),logic_weaken(g,number));
 Theorem previous=fol_object_congruence(logic_eq_symmetry(normal),term(mul,ctx_lift(w),un(require_successor(state),b)));
 Theorem step=logic_eq_transitive(previous,interval_law(g,"int-nat-mul-step",w,n));
 step=interval_match(step,eq_value(next,sum));
 Theorem successor=fol_eq_rewrite_bounded(logic_and_left(expected),fol_object_congruence(logic_eq_symmetry(step),un(nat,b)),NULL);

 Symbol premise=set_in(Y,next),h=and(g,premise),goal=product_block_position(w,sn,Y);
 Theorem result=logic_and_right(logic_assume(h));
 result=fol_eq_rewrite_bounded(result,fol_object_congruence(logic_weaken(h,step),set_in(ctx_lift(Y),b)),NULL);
 Symbol shift=interval_shift(p,w),shifted=term(add,ctx_lift(p),b);
 Theorem span=logic_weaken(h,logic_and_left(logic_and_right(expected)));
 result=fol_eq_rewrite_bounded(result,fol_object_congruence(logic_eq_symmetry(span),set_in(ctx_lift(Y),b)),NULL);
 Theorem cases=fol_rewrite(result,set_union2_membership(Y,p,shift));
 ThmBody branches=app(get_thm(cases)->y,boolean.Or);
 Symbol left=and(h,branches.x),right=and(h,branches.y);
 Theorem earlier=interval_apply(logic_weaken(left,logic_and_right(old)),logic_and_right(logic_assume(left)));
 Symbol witness=fol_witness(get_thm(earlier)->y,true);
 Theorem original=fol_exists_eliminate(earlier);
 Theorem ij=logic_and_left(original);
 Symbol row=un(boolean.P0,witness);
 Theorem row_inside=product_block_grow(n,row,logic_and_left(ij));
 Theorem current=bool_implications_conjoin(row_inside,logic_and_right(ij));
 Theorem from_left=fol_exists_intro(goal,witness,bool_implications_conjoin(current,logic_and_right(original)));

 Theorem image=fol_rewrite(logic_and_right(logic_assume(right)),set_image_membership(Y,w,shifted));
 Symbol offset=fol_witness(get_thm(image)->y,true);
 Theorem witness_position=fol_exists_eliminate(image);
 Theorem last=logic_from_truth(right,proof_equation(eq_reflexive(n)));
 last=logic_or_intro(last,set_in(n,n),true);
 last=fol_rewrite_reverse(last,product_successor_membership(n,n));
 Symbol pair=term(boolean.Pair,n,offset);
 Theorem fields=bool_implications_conjoin(last,logic_and_left(witness_position));
 Theorem equality=logic_and_right(witness_position);
 Theorem row_value=bool_implications_conjoin(fields,equality);
 Theorem from_right=fol_exists_intro(goal,pair,row_value);
 Theorem all=logic_curry(logic_or_cases(cases,from_left,from_right));
 return logic_curry(bool_implications_conjoin(successor,all));
}
static Theorem natural_product_position(void){
 prepare_set_theory("nat-zero");prepare_set_theory("successor-membership");
 prepare_arithmetic("int-nat-mul-zero");prepare_arithmetic("int-nat-mul-step");
 prepare_arithmetic("natural-add-interval");prepare_arithmetic("to-nat-identity");
 Symbol w=un(boolean.P0,X),n=un(boolean.P1,X),mul=require_integer_nat_mul(state),succ=require_successor(state),
  add=require_integer_add(state);
 FolOperator ops[]={{mul,0,2},{succ,0,1},{nat,0,1},{add,0,2}};
 FolFold scopes[4];fol_operators_begin(scopes,4,ops);
 Symbol z=boolean.False,zero=term(mul,w,z),test=un(nat,w),in=set_in(Y,zero);
 Symbol g=and(test,in),goal=product_block_position(w,z,Y);
 Theorem empty=exact_arithmetic("int-nat-mul-zero",w,Y);
 Theorem natural=logic_from_truth(test,proof_equation(set_law("nat-zero",X,Y)));
 natural=fol_rewrite_reverse(natural,proof_diagonal_congruence(nat,empty));
 Theorem before=fol_rewrite(logic_and_right(logic_assume(g)),proof_congruence(sets.In,proof_refl(Y),empty));
 Theorem impossible=fol_rewrite(before,set_empty(Y));
 Theorem any=boolean_tautology(term(boolean.Impl,z,goal),1,&goal);
 Theorem witnesses=interval_apply(logic_from_truth(g,proof_equation(any)),impossible);
 Theorem base_parts=bool_implications_conjoin(natural,logic_curry(witnesses));
 Theorem base=logic_close(logic_curry(logic_weaken(and(boolean.True,test),base_parts)));
 Symbol body=term(boolean.Impl,un(nat,ctx_lift(w)),product_block_property(ctx_lift(w),context.Bvar0,ctx_lift(Y)));
 Theorem induction=natural_induction(body,base,product_block_step,mul);
 Symbol premise=and(and(test,un(nat,n)),set_in(Y,term(mul,w,n)));
 Theorem given=logic_assume(premise),types=logic_and_left(given);
 Theorem at=fol_all_eliminate(logic_from_truth(premise,proof_equation(induction)),n);
 at=interval_apply(at,logic_and_right(types));at=interval_apply(at,logic_and_left(types));
 Theorem result=interval_apply(logic_and_right(at),logic_and_right(given));
 fol_operators_end(scopes,4);return result;
}
