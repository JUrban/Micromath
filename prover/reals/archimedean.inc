/* The exterior point of a cut supplies a strict bound without any repeated
 * fraction arithmetic: a rational-library theorem gives its natural bound. */
static Theorem archimedean(void) {
  const char *deps[]={"real-cut-valid","real-encode-rational","real-cut-encode"};
  for(unsigned i=0;i<3;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("rat-natural-bound"));
  require_rational_theorem(state,rational_challenge("to-rat-identity"));
  Symbol cut=require_real_cut(state),rcut=require_rational_cut(state),natural=require_natural(state);
  Symbol to=require_to_rat(state),num=require_rational_numerator(state),pn=require_to_nat(state),succ=require_successor(state);
  Symbol ops[]={cut,rcut,natural,to,num,pn,succ,require_rational(state),require_rational_less(state),require_real_less(state),require_real_le(state),require_dedekind_cut(state)};
  for(unsigned i=0;i<8;++i)fol_prove_unary(ops[i]);
  for(unsigned i=0;i<12;++i)proof_recipes_add_constructor(ops[i]);
  fol_prove_constant(require_rational_set(state));
  FolFold folds[12];for(unsigned i=0;i<12;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol a=unary(cut,X),w=set_subset_witness(require_rational_set(state),a);
  Theorem outside=cut_outside(a,logic_from_truth(boolean.True,real_fact("real-cut-valid",X,X)));
  Symbol n=unary(succ,unary(pn,unary(num,unary(to,w)))),cn=unary(rcut,n);
  Theorem bound=logic_from_truth(boolean.True,rat_fact("rat-natural-bound",w,w));
  Theorem number=logic_and_left(bound),rational=rational_natural_embedding(state,number);
  Theorem member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(outside),logic_and_right(bound)),cut_member(w,n));
  Theorem failed=set_subset_refute(cn,a,w,member,logic_and_right(outside));
  Theorem decoded=logic_eq_symmetry(decode_rational_under(n,rational));
  Theorem change=fol_object_congruence(decoded,unary(boolean.Not,term(sets.Subset,context.Bvar0,ctx_lift(a))));
  failed=logic_eq_rewrite(failed,change);
  Theorem less=logic_rewrite_reverse(matched(failed,get_thm(real_less_open(X,n))->f),real_less_open(X,n));
  Symbol statement=definition_require(state,&real_challenge("real-archimedean")->recipe);
  Symbol target=get_thm(opened(statement,X,Y))->f;
  Theorem result=logic_close(fol_exists_intro(target,n,bool_implications_conjoin(number,less)));
  for(int i=11;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
