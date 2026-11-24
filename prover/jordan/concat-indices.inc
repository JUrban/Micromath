/* Reuse natural interval addition; no integer-order case split is needed. */
static Theorem sum_natural_interval(Symbol n,Symbol m,Theorem numbers) {
  Theorem law=walk_arithmetic_truth("natural-add-interval",n,m);ThmBody implication=topology_application(get_thm(law)->f,boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(numbers)->x,law),topology_matched(numbers,implication.x));
}
static Theorem sum_index_partition(void) {
  require_arithmetic_theorem(topology_state,arithmetic_challenge("natural-add-interval"));require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-assoc"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));
  FolFold folds[4];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),ops[]={nat,succ,add,sets.Disjoint};for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol g=term(boolean.And,unary(nat,X),unary(nat,Y)),sm=unary(succ,Y);
  Theorem given=logic_assume(g),nn=logic_and_left(given),nm=logic_and_right(given),original=sum_natural_interval(X,Y,given),natural=logic_and_left(original);
  Theorem nsm=topology_walk_set_apply("nat-successor",Y,Y,nm),extended=sum_natural_interval(X,sm,bool_implications_conjoin(nn,nsm)),rest=logic_and_right(extended);
  Theorem step=topology_guarded_argument(add,arithmetic_natural_successor_add(topology_state,nm),X,true);
  step=topology_equal_chain(step,topology_exact_under(g,proof_symm(topology_exact_truth(walk_arithmetic_truth("int-add-assoc",term(boolean.Pair,X,Y),boolean.True)))));
  step=topology_equal_chain(step,logic_eq_symmetry(arithmetic_natural_successor_add(topology_state,natural)));
  Theorem same=topology_equal_chain(logic_and_left(rest),step);
  Theorem result=walk_finish("sum-index-partition",bool_implications_conjoin(natural,bool_implications_conjoin(same,logic_and_right(rest))));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem sum_index_left(void) {
  require_topology_theorem(topology_state,jordan_challenge("sum-index-partition"));
  FolFold folds[3];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),ops[]={nat,succ,add};for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol n=unary(boolean.P0,X),m=unary(boolean.P1,X),g=term(boolean.And,term(boolean.And,unary(nat,n),unary(nat,m)),set_in(Y,n));
  Theorem given=logic_assume(g),partition=topology_implication("sum-index-partition",n,m,logic_and_left(given)),same=logic_and_left(logic_and_right(partition));ThmBody eq=topology_application(get_thm(same)->y,equality_axioms.Eq),sum=topology_application(eq.x,sets.Union2);
  Theorem member=logic_or_intro(logic_and_right(given),set_in(Y,sum.y),false);member=logic_rewrite_reverse(member,set_union2_membership(Y,n,sum.y));
  Theorem result=logic_eq_rewrite(member,topology_guarded_argument(sets.In,same,Y,true));result=walk_finish("sum-index-left",result);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem sum_index_shift(void) {
  require_topology_theorem(topology_state,jordan_challenge("sum-index-partition"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-successor"));require_set_theory_theorem(topology_state,set_theory_challenge("nat-member"));
  (void)arithmetic_translation_cancel(topology_state,X,Y);
  FolFold folds[5];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),sub=require_integer_sub(topology_state),ops[]={nat,succ,add,sub,sets.Disjoint};for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol n=unary(boolean.P0,X),m=unary(boolean.P1,X),sm=unary(succ,m),value=term(add,n,Y),body=term(add,ctx_lift(n),context.Bvar0),shift=set_image(sm,body),g=term(boolean.And,term(boolean.And,unary(nat,n),unary(nat,m)),set_in(Y,sm));
  Theorem given=logic_assume(g),numbers=logic_and_left(given),member=logic_and_right(given),partition=topology_implication("sum-index-partition",n,m,numbers),rest=logic_and_right(partition),same=logic_and_left(rest),disjoint=logic_and_right(rest);
  Theorem law=set_image_membership(value,sm,body),exists=fol_exists_intro(get_thm(law)->f,Y,bool_implications_conjoin(member,logic_from_truth(g,proof_equation(eq_reflexive(value)))));
  Theorem inShift=logic_rewrite_reverse(exists,law),inside=logic_or_intro(inShift,set_in(value,n),true);
  inside=logic_rewrite_reverse(inside,set_union2_membership(value,n,shift));inside=logic_eq_rewrite(inside,topology_guarded_argument(sets.In,same,value,true));
  disjoint=logic_rewrite(topology_matched(disjoint,term(sets.Disjoint,n,shift)),set_disjoint_symmetric(n,shift));
  Theorem outside=set_disjoint_member(shift,n,value,disjoint,inShift);
  Theorem nsm=topology_walk_set_apply("nat-successor",m,m,logic_and_right(numbers)),ny=topology_walk_set_apply("nat-member",sm,Y,bool_implications_conjoin(nsm,member));
  Theorem cancel=topology_equal_chain(topology_exact_under(g,arithmetic_translation_cancel(topology_state,n,Y)),walk_integer_fixed(Y,ny));
  Theorem result=walk_finish("sum-index-shift",bool_implications_conjoin(inside,bool_implications_conjoin(outside,cancel)));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

/* Keep successor translation independent of the geometric application. */
static Theorem sum_index_successor(void) {
  require_arithmetic_theorem(topology_state,arithmetic_challenge("natural-add-interval"));
  require_arithmetic_theorem(topology_state,arithmetic_challenge("int-add-assoc"));
  FolFold folds[4];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),next=require_natural_successor(topology_state),ops[]={nat,succ,add,next};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol g=term(boolean.And,unary(nat,X),unary(nat,Y)),sum=term(add,X,Y);
  Theorem given=logic_assume(g),ny=logic_and_right(given),ns=logic_and_left(sum_natural_interval(X,Y,given));
  Theorem result=topology_equal_chain(topology_walk_next_as_successor(sum,ns),arithmetic_natural_successor_add(topology_state,ns));
  result=topology_equal_chain(result,topology_exact_under(g,topology_exact_truth(walk_arithmetic_truth("int-add-assoc",term(boolean.Pair,X,Y),boolean.True))));
  Theorem last=topology_equal_chain(topology_walk_next_as_successor(Y,ny),arithmetic_natural_successor_add(topology_state,ny));
  result=topology_equal_chain(result,topology_guarded_argument(add,logic_eq_symmetry(last),X,true));
  result=walk_finish("sum-index-successor",result);
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

/* The strict counterpart of sum-index-shift does not need subtraction. */
static Theorem sum_index_strict(void) {
  require_arithmetic_theorem(topology_state,arithmetic_challenge("natural-add-interval"));
  FolFold folds[3];Symbol nat=require_natural(topology_state),add=require_integer_add(topology_state),ops[]={nat,add,sets.Disjoint};
  for(unsigned i=0;i<3;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),m=unary(boolean.P1,X),g=term(boolean.And,term(boolean.And,unary(nat,a),unary(nat,m)),set_in(Y,m)),value=term(add,a,Y);
  Theorem given=logic_assume(g),partition=sum_natural_interval(a,m,logic_and_left(given)),same=logic_and_left(logic_and_right(partition));
  ThmBody sum=topology_application(topology_application(get_thm(same)->y,equality_axioms.Eq).x,sets.Union2),image=topology_application(sum.y,sets.Image);
  Theorem law=set_image_membership(value,image.x,image.y),inside=fol_exists_intro(get_thm(law)->f,Y,bool_implications_conjoin(logic_and_right(given),logic_from_truth(g,proof_equation(eq_reflexive(value)))));
  inside=logic_rewrite_reverse(inside,law);inside=logic_rewrite_reverse(logic_or_intro(inside,set_in(value,a),true),set_union2_membership(value,a,sum.y));
  Theorem result=logic_eq_rewrite(inside,topology_guarded_argument(sets.In,same,value,true));result=walk_finish("sum-index-strict",result);
  for(int i=2;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem natural_interval_inclusion(void) {
  require_arithmetic_theorem(topology_state,arithmetic_challenge("natural-add-interval"));
  const char *deps[]={"ordinal-subset-order","transitive-successor-subset","nat-successor","successor-membership"};
  for(unsigned i=0;i<4;++i)require_set_theory_theorem(topology_state,set_theory_challenge(deps[i]));
  FolFold folds[4];Symbol nat=require_natural(topology_state),succ=require_successor(topology_state),add=require_integer_add(topology_state),ordinal=require_ordinal(topology_state),ops[]={nat,succ,add,ordinal};
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=unary(boolean.P0,X),m=unary(boolean.P1,X),sum=term(add,a,m),sn=unary(succ,Y),g=term(boolean.And,term(boolean.And,unary(nat,a),unary(nat,m)),term(boolean.And,unary(nat,Y),set_in(sum,sn)));
  Theorem given=logic_assume(g),nn=logic_and_left(logic_and_right(given)),end=logic_and_right(logic_and_right(given)),ns=logic_and_left(sum_natural_interval(a,m,logic_and_left(given)));
  Theorem os=logic_and_left(logic_rewrite(ns,topology_opened(nat,sum,sum))),on=logic_and_left(logic_rewrite(nn,topology_opened(nat,Y,Y)));
  Theorem comparison=topology_walk_set_apply("ordinal-subset-order",sum,Y,bool_implications_conjoin(os,on));
  Theorem order=logic_rewrite(end,topology_exact_truth(topology_walk_set_truth("successor-membership",Y,sum))),first=logic_eq_rewrite(order,logic_eq_symmetry(comparison));
  Theorem nsn=topology_walk_set_apply("nat-successor",Y,Y,nn),osn=logic_and_left(logic_rewrite(nsn,topology_opened(nat,sn,sn))),trans=logic_and_left(logic_rewrite(osn,topology_opened(ordinal,sn,sn)));
  Theorem closed=topology_walk_set_apply("transitive-successor-subset",sum,sn,trans);closed=logic_eq_rewrite(end,logic_eq_symmetry(closed));
  Theorem result=walk_finish("natural-interval-inclusion",bool_implications_conjoin(first,closed));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
