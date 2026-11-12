/* Rational separation of arbitrary real cuts. */
static Theorem real_less_open(Symbol a,Symbol b) {
  Theorem t=opened(require_real_less(state),a,b);
  return real_chain(t,proof_diagonal_congruence(boolean.Not,comparison_cuts(require_real_le(state),b,a)));
}
static Theorem decode_rational_under(Symbol x,Theorem rational) {
  Symbol g=get_thm(rational)->x,cut=require_real_cut(state);
  Theorem normalized=rat_use("to-rat-identity",x,x,rational);
  Theorem t=logic_eq_symmetry(unary_equality(cut,normalized));
  return equal_chain(t,exact_under(g,decode_rational(x)));
}
static Theorem rational_density(void) {
  const char *deps[]={"real-cut-valid","real-encode-rational","real-cut-encode"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("rat-less-irreflexive"));
  require_rational_theorem(state,rational_challenge("to-rat-identity"));
  Symbol cut=require_real_cut(state),rcut=require_rational_cut(state),rat=require_rational(state),less=require_real_less(state);
  Symbol ops[]={cut,rcut,rat,less,require_real_le(state),require_dedekind_cut(state),require_rational_less(state),require_rational_set(state)};
  for(unsigned i=0;i<3;++i)fol_prove_unary(ops[i]);
  FolFold folds[8];for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Symbol a=unary(cut,X),b=unary(cut,Y),g=term(less,X,Y);
  Theorem failed=logic_rewrite(logic_assume(g),real_less_open(X,Y));
  Theorem apart=failed_subset(failed,b,a);Symbol z=set_subset_witness(b,a);
  Theorem typed=logic_from_truth(g,real_fact("real-cut-valid",Y,Y)),member=logic_and_left(apart);
  Theorem rz=cut_member_rational(b,z,typed,member);
  Theorem at=fol_all_eliminate(cut_property(typed,4),z);ThmBody implication=real_application(get_thm(at)->y,boolean.Impl);
  Theorem exists=logic_apply(at,matched(member,implication.x));Symbol w=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists),mw=logic_and_left(witness),rw=cut_member_rational(b,w,typed,mw);
  Symbol cw=unary(rcut,w);Theorem membership=cut_member(z,w);
  Theorem zw=logic_rewrite_reverse(matched(bool_implications_conjoin(rz,logic_and_right(witness)),get_thm(membership)->f),membership);
  Theorem lower=set_subset_refute(cw,a,z,zw,logic_and_right(apart));
  Theorem notself=logic_from_truth(g,rat_fact("rat-less-irreflexive",w,w));
  Theorem law=proof_trans(proof_diagonal_congruence(boolean.Not,cut_member(w,w)),bool_not_and(unary(rat,w),term(require_rational_less(state),w,w)));
  notself=logic_rewrite_reverse(logic_or_intro(notself,unary(boolean.Not,unary(rat,w)),true),law);
  Theorem upper=set_subset_refute(b,cw,w,mw,notself);
  Theorem decoded=decode_rational_under(w,rw),backward=logic_eq_symmetry(decoded);
  Theorem change=fol_object_congruence(backward,unary(boolean.Not,term(sets.Subset,context.Bvar0,ctx_lift(a))));
  lower=logic_eq_rewrite(lower,change);
  Theorem opening=real_less_open(X,w);lower=logic_rewrite_reverse(matched(lower,get_thm(opening)->f),opening);
  change=fol_object_congruence(backward,unary(boolean.Not,term(sets.Subset,ctx_lift(b),context.Bvar0)));
  upper=logic_eq_rewrite(upper,change);
  opening=real_less_open(w,Y);upper=logic_rewrite_reverse(matched(upper,get_thm(opening)->f),opening);
  Symbol statement=definition_require(state,&real_challenge("real-rational-density")->recipe);
  ThmBody target=real_application(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem result=fol_exists_intro(target.y,w,bool_implications_conjoin(rw,bool_implications_conjoin(lower,upper)));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}
