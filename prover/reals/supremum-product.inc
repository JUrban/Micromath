/* Membership in the supremum's actual lower union. There is no separate
 * cut-product construction and no extensional product-conversion theorem. */
static Symbol product_positive_body(void) {
  Symbol less=require_rational_less(state),p=context.Bvar0;
  return and(term(less,boolean.False,unary(boolean.P0,p)),term(less,boolean.False,unary(boolean.P1,p)));
}
static Symbol product_approximation_domain(Symbol a,Symbol b) {
  return set_select(term(sets.CartProd,a,b),product_positive_body());
}
static Symbol product_approximation_family(Symbol a,Symbol b) {
  return set_union2(set_singleton(boolean.False),set_image(product_approximation_domain(a,b),rational_binary_body(require_rational_mul(state))));
}
static Theorem product_index_membership(Symbol p,Symbol a,Symbol b) {
  Symbol domain=term(sets.CartProd,a,b),body=product_positive_body();
  Theorem t=set_select_membership(p,domain,body);
  return real_chain(t,proof_congruence(boolean.And,set_product_membership(p,a,b),fol_evaluate(p,body)));
}
static Theorem product_family_member(Symbol z,Symbol a,Symbol b) {
  Symbol mul=require_rational_mul(state),cut=require_real_cut(state);
  Symbol domain=product_approximation_domain(a,b),body=rational_binary_body(mul),image=set_image(domain,body),zero=boolean.False;
  Symbol single=set_singleton(zero),family=product_approximation_family(a,b),p0=unary(boolean.P0,context.Bvar0),p1=unary(boolean.P1,context.Bvar0);
  Symbol less=require_rational_less(state);
  Symbol guard=and(and(set_in(p0,ctx_lift(a)),set_in(p1,ctx_lift(b))),and(term(less,zero,p0),term(less,zero,p1)));
  Symbol formula=and(unary(require_rational(state),z),term(boolean.Or,term(less,z,zero),quant_exists_and(guard,term(less,ctx_lift(z),term(mul,p0,p1)))));
  Theorem membership=proof_refl(formula);
  Symbol g=set_in(z,cut_family(family));FamilyWitness w=family_eliminate(z,family,logic_assume(g));
  Theorem cases=logic_rewrite(w.index,set_union2_membership(w.value,single,image)),branches[2];
  ThmBody either=real_application(get_thm(cases)->y,boolean.Or);Symbol h=and(g,either.x);
  Theorem equal=logic_rewrite(logic_extract(h,either.x),set_singleton_membership(w.value,zero));
  Theorem member=logic_eq_rewrite(logic_weaken(h,w.member),logic_eq_argument(sets.In,unary_equality(cut,equal),z,true));
  member=logic_rewrite(member,proof_congruence(sets.In,proof_refl(z),real_cut_zero()));
  Theorem pieces=logic_rewrite(member,cut_member(z,zero));
  branches[0]=product_membership_negative_intro(membership,logic_and_left(pieces),logic_and_right(pieces));
  h=and(g,either.y);Theorem law=set_image_membership(w.value,domain,body),ex=logic_rewrite(logic_extract(h,either.y),law);
  Symbol p=fol_witness(get_thm(ex)->y,true),u=unary(boolean.P0,p),q=unary(boolean.P1,p),value=term(mul,u,q);
  Theorem witness=fol_exists_eliminate(ex),indexed=logic_rewrite(logic_and_left(witness),product_index_membership(p,a,b));
  Theorem coords=logic_and_right(logic_and_left(indexed)),positive=logic_and_right(indexed);
  equal=matched(logic_and_right(witness),eq_value(w.value,value));
  member=logic_eq_rewrite(logic_weaken(h,w.member),logic_eq_argument(sets.In,unary_equality(cut,equal),z,true));
  member=logic_rewrite(member,proof_congruence(sets.In,proof_refl(z),rational_operation_cut(mul,u,q)));
  pieces=logic_rewrite(member,cut_member(z,value));
  ProductWitness pw={u,q,logic_and_left(coords),logic_and_right(coords),logic_and_left(positive),logic_and_right(positive),logic_and_right(pieces)};
  branches[1]=product_membership_positive_intro(membership,pw,logic_and_left(pieces),pw.below);
  Theorem forward=logic_or_cases(cases,branches[0],branches[1]);

  g=formula;pieces=logic_assume(g);
  Theorem rational=logic_and_left(pieces);cases=logic_and_right(pieces);either=real_application(get_thm(cases)->y,boolean.Or);
  h=and(g,either.x);
  member=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,rational),logic_extract(h,either.x)),cut_member(z,zero));
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),real_cut_zero()));
  indexed=logic_rewrite_reverse(logic_from_truth(h,proof_equation(eq_reflexive(zero))),set_singleton_membership(zero,zero));
  indexed=logic_rewrite_reverse(logic_or_intro(indexed,set_in(zero,image),false),set_union2_membership(zero,single,image));
  branches[0]=family_introduce(z,family,zero,indexed,member);
  h=and(g,either.y);pw=product_witness(logic_extract(h,either.y));
  p=term(boolean.Pair,pw.a,pw.b);value=term(mul,pw.a,pw.b);
  Theorem shape=logic_from_truth(h,proof_equation(eq_reflexive(p)));
  indexed=bool_implications_conjoin(bool_implications_conjoin(shape,bool_implications_conjoin(pw.first,pw.second)),bool_implications_conjoin(pw.positive_a,pw.positive_b));
  law=product_index_membership(p,a,b);indexed=logic_rewrite_reverse(matched(indexed,get_thm(law)->f),law);
  law=set_image_membership(value,domain,body);
  equal=logic_from_truth(h,proof_equation(eq_reflexive(value)));
  ex=fol_exists_intro(get_thm(law)->f,p,bool_implications_conjoin(indexed,equal));
  indexed=logic_rewrite_reverse(ex,law);
  indexed=logic_rewrite_reverse(logic_or_intro(indexed,set_in(value,single),true),set_union2_membership(value,single,image));
  member=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,rational),pw.below),cut_member(z,value));
  member=logic_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),rational_operation_cut(mul,pw.a,pw.b)));
  branches[1]=family_introduce(z,family,value,indexed,member);
  return bool_implies_antisymm(forward,logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem product_member_schema(Symbol z,Symbol a,Symbol b) {
  product_membership_prepare();
  Symbol ops[]={require_real_cut(state),require_rational_cut(state),require_real_product_lower_set(state),require_rational_mul(state),require_rational_less(state),require_rational(state)};
  fol_prove_constant(require_rational_set(state));
  fol_prove_unary(ops[0]);fol_prove_unary(ops[1]);fol_prove_unary(ops[5]);
  FolFold folds[6];for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem t=proof_congruence(sets.In,proof_refl(z),opened(ops[2],a,b));
  t=real_chain(t,product_family_member(z,a,b));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return t;
}
/* Only unfold the two definitions: realSup encodes this same lower union. */
static Theorem positive_product_definition_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol pos=require_real_pos(state),cut=require_real_cut(state),enc=require_real_encode(state);
  Symbol ca=unary(cut,unary(pos,a)),cb=unary(cut,unary(pos,b)),family=product_approximation_family(ca,cb);
  Theorem t=real_chain(opened(require_real_positive_mul(state),a,b),opened(require_real_sup(state),family,family));
  return real_chain(t,proof_diagonal_congruence(enc,proof_symm(opened(require_real_product_lower_set(state),ca,cb))));
}
/* Package this definitional unfold with projected formals: a bare formal X
 * can otherwise expose realPos's body during identity substitution. No
 * set-extensionality or alternative product construction is involved. */
static Theorem positive_product_definition(Symbol a,Symbol b) {
  Symbol ops[]={require_real_pos(state),require_real_cut(state),require_real_sup(state)};
  for(unsigned i=0;i<3;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  const ProofRecipe r={.library=true,.name="real positive product definition.v1",.arity=3,.equation=true,.derive=positive_product_definition_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
