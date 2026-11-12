/* Finite directedness is packaged with explicit maximum witnesses, avoiding
 * a fresh quantified choice each time two cut witnesses must be combined. */
static Theorem cut_maximum_schema(Symbol a,Symbol u,Symbol v) {
  Symbol valid=require_dedekind_cut(state),le=require_rational_le(state);
  Symbol g=and(unary(valid,a),and(set_in(u,a),set_in(v,a)));
  Theorem typed=logic_extract(g,unary(valid,a)),members[]={logic_extract(g,set_in(u,a)),logic_extract(g,set_in(v,a))};
  Symbol values[]={u,v};Theorem normalized[2];
  for(unsigned i=0;i<2;++i)normalized[i]=rat_use("to-rat-identity",values[i],values[i],cut_member_rational(a,values[i],typed,members[i]));
  Theorem cases=logic_from_truth(g,rat_fact("rat-max-cases",u,v)),branches[2];ThmBody choices=real_application(get_thm(cases)->y,boolean.Or);
  Symbol options[]={choices.x,choices.y};
  for(unsigned i=0;i<2;++i) {
    Symbol h=and(g,options[i]);Theorem same=equal_chain(logic_extract(h,options[i]),logic_weaken(h,normalized[i]));
    Theorem change=logic_eq_argument(sets.In,same,a,false);
    branches[i]=logic_eq_rewrite(logic_weaken(h,members[i]),logic_eq_symmetry(change));
  }
  Theorem member=logic_or_cases(cases,branches[0],branches[1]);
  Theorem first=logic_from_truth(g,rational_maximum_upper(state,u,v));
  Theorem second=rational_maximum_upper(state,v,u);
  second=logic_from_truth(g,real_chain(second,proof_congruence(le,proof_refl(v),rational_equation(state,"rat-max-comm",v,u))));
  return bool_implications_conjoin(member,bool_implications_conjoin(first,second));
}
static Theorem cut_maximum_law(Symbol a,Symbol u,Symbol v) {
  const char *deps[]={"rat-max-cases","rat-min-absorption","rat-max-comm","to-rat-identity"};
  for(unsigned i=0;i<4;++i)require_rational_theorem(state,rational_challenge(deps[i]));
  Symbol ops[]={require_dedekind_cut(state),require_rational_max(state),require_rational_le(state),require_rational(state),require_to_rat(state)};
  fol_prove_unary(ops[0]);fol_prove_unary(ops[3]);fol_prove_unary(ops[4]);
  FolFold folds[5];for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  const ProofRecipe r={.library=true,.name="real cut directed maximum.v1",.arity=3,.derive=cut_maximum_schema};
  Theorem result=proof_recipe_apply(&r,a,u,v);
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem cut_maximum_members(void) {
  return proof_equation(cut_maximum_law(unary(boolean.P0,X),unary(boolean.P1,X),Y));
}
