/* Native radix-block calculations. Only the reusable lemma builders unfold D.
 * Concrete additions/shifts transport digit equalities under D and finish by
 * its zero/power cases. */
static Symbol numeral_digi_constructor(NumeralProver *p,NumeralNode *r) {
  Symbol f=definition_numeral_digicons(p->definitions,r->symbol);
  proof_recipes_add_constructor(f);return f;
}
static Theorem numeral_digi_empty_derive(Symbol f,Symbol l,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol r=definition_numeral_digicons_radix(state,f),add=require_integer_add(state);
  Theorem t=opened(f,boolean.False,l);
  t=proof_trans(t,proof_congruence(add,exact_arithmetic("int-mul-zero-left",r,r),proof_refl(l)));
  return proof_trans(t,exact_arithmetic("int-add-zero-left",l,l));
}
/* D_r(h,l) = its canonical numeral, for h,l<r. Powers retain their existing
 * square node; its D_r(1,0) application equality is proved and cached once. */
static Theorem numeral_digi_pack(NumeralProver *p,NumeralNode *h,NumeralNode *r,NumeralNode *l) {
  theory_require(h->rank<r->rank && l->rank<r->rank,"native digit bounds");
  Symbol f=numeral_digi_constructor(p,r);
  if (h==p->zero) {
    ProofRecipe recipe={.name="numeral digiCons empty high.v1",.arity=1,.equation=true,
      .derive_for=numeral_digi_empty_derive,.parameter=f};
    return proof_trans(proof_recipe_apply(&recipe,l->symbol,Y,Y),numeral_normal(p,l));
  }
  if (h==p->one && l==p->zero) {
    if (!r->block_form) {
      Theorem t=numeral_digi_zero(f,boolean.True);
      t=proof_trans(t,numeral_one_product(r->symbol));
      r->block_form=theory_retain(proof_trans(t,numeral_normal(p,r)));
    }
    return r->block_form;
  }
  return proof_refl(term(f,h->symbol,l->symbol));
}
static Theorem numeral_digi_join_derive(Symbol f,Symbol h,Symbol k,Symbol l) {
  Symbol r=definition_numeral_digicons_radix(state,f),add=require_integer_add(state),mul=require_integer_mul(state);
  Theorem t=opened(f,h,term(f,k,l));
  t=proof_trans(t,proof_congruence(add,proof_refl(term(mul,h,r)),opened(f,k,l)));
  t=proof_trans(t,numeral_join(h,k,r,l));
  return proof_trans(t,proof_symm(opened(f,term(add,h,k),l)));
}
static Theorem numeral_digi_join(Symbol f,Symbol h,Symbol k,Symbol l) {
  ProofRecipe recipe={.name="numeral digiCons collect.v1",.arity=3,.equation=true,
    .derive_for=numeral_digi_join_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,k,l);
}
/* The common one-digit carry avoids a third template argument. */
static Theorem numeral_digi_carry_folded_derive(Symbol f,Symbol h,Symbol l,Symbol unused) {
  (void)unused;
  Theorem t=proof_congruence(f,proof_refl(h),numeral_digi_one(f,l));
  return proof_trans(t,numeral_digi_carry(f,h,l));
}
static Theorem numeral_digi_carry_folded(Symbol f,Symbol h,Symbol l) {
  ProofRecipe recipe={.name="numeral digiCons folded carry.v1",.arity=2,.equation=true,
    .derive_for=numeral_digi_carry_folded_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,Y);
}
static Symbol numeral_digi_next(Symbol f) {
  Symbol r=definition_numeral_digicons_radix(state,f);
  Symbol next=definition_numeral_digicons(state,un(require_integer_square(state),r));
  proof_recipes_add_constructor(next);return next;
}
/* D_r(D_r(a,b),l) = D_(r*r)(a,D_r(b,l)). */
static Theorem numeral_digi_rebase_derive(Symbol f,Symbol a,Symbol b,Symbol l) {
  Symbol r=definition_numeral_digicons_radix(state,f),next=numeral_digi_next(f);
  Symbol add=require_integer_add(state),mul=require_integer_mul(state),rr=un(require_integer_square(state),r);
  Theorem t=opened(f,term(f,a,b),l);
  Theorem high=proof_congruence(mul,opened(f,a,b),proof_refl(r));
  high=proof_trans(high,numeral_shift_block(a,r,b));
  t=proof_trans(t,proof_congruence(add,high,proof_refl(l)));
  t=proof_trans(t,sum_associate(term(mul,a,rr),term(mul,b,r),l));
  t=proof_trans(t,proof_congruence(add,proof_refl(term(mul,a,rr)),proof_symm(opened(f,b,l))));
  return proof_trans(t,proof_symm(opened(next,a,term(f,b,l))));
}
static Theorem numeral_digi_rebase(Symbol f,Symbol a,Symbol b,Symbol l) {
  numeral_digi_next(f);
  ProofRecipe recipe={.name="numeral digiCons rebase.v1",.arity=3,.equation=true,
    .derive_for=numeral_digi_rebase_derive,.parameter=f};
  return proof_recipe_apply(&recipe,a,b,l);
}
/* Normalize D_r(h,l) with h,l<r*r, without an expanded mul/add intermediate.
 * This also handles a shared radix node appearing as either coefficient. */
static Theorem numeral_digi_finish(NumeralProver *p,NumeralNode *h,NumeralNode *r,NumeralNode *l) {
  theory_require(h->rank<=r->rank && l->rank<=r->rank,"native overflow bounds");
  Symbol f=numeral_digi_constructor(p,r);
  Theorem t=proof_refl(term(f,h->symbol,l->symbol));
  if (l->rank==r->rank) {
    Theorem split=proof_symm(numeral_digi_pack(p,l->high,r,l->low));
    t=proof_trans(t,proof_congruence(f,proof_refl(h->symbol),split));
    Theorem join=l->high==p->one?numeral_digi_carry_folded(f,h->symbol,l->low->symbol):
      numeral_digi_join(f,h->symbol,l->high->symbol,l->low->symbol);
    t=proof_trans(t,join);
    Theorem high=numeral_add_at(p,h,l->high);
    t=proof_trans(t,proof_congruence(f,high,proof_refl(l->low->symbol)));
    h=numeral_node(p,get_thm(high)->f);l=l->low;
  }
  if (h->rank<r->rank) return proof_trans(t,numeral_digi_pack(p,h,r,l));
  theory_require(h->rank==r->rank,"native high overflow bounds");
  t=proof_trans(t,proof_congruence(f,proof_symm(numeral_digi_pack(p,h->high,r,h->low)),proof_refl(l->symbol)));
  t=proof_trans(t,numeral_digi_rebase(f,h->high->symbol,h->low->symbol,l->symbol));
  NumeralNode *rr=numeral_node(p,un(p->square,r->symbol));Symbol next=numeral_digi_constructor(p,rr);
  Theorem low=numeral_digi_pack(p,h->low,r,l);
  t=proof_trans(t,proof_congruence(next,proof_refl(h->high->symbol),low));
  return proof_trans(t,numeral_digi_pack(p,h->high,rr,numeral_node(p,get_thm(low)->f)));
}
static Theorem numeral_digi_add_aligned(NumeralProver *p,NumeralNode *a,NumeralNode *b) {
  theory_require(a->rank==b->rank,"aligned native addition");
  NumeralNode *r=a->radix;Symbol f=numeral_digi_constructor(p,r);
  Theorem split=proof_congruence(p->add,proof_symm(numeral_digi_pack(p,a->high,r,a->low)),
    proof_symm(numeral_digi_pack(p,b->high,r,b->low)));
  Theorem t=proof_trans(split,numeral_digi_add(f,a->high->symbol,a->low->symbol,b->high->symbol,b->low->symbol));
  Theorem high=numeral_add_at(p,a->high,b->high),low=numeral_add_at(p,a->low,b->low);
  t=proof_trans(t,proof_congruence(f,high,low));
  return proof_trans(t,numeral_digi_finish(p,numeral_node(p,get_thm(high)->f),r,numeral_node(p,get_thm(low)->f)));
}
/* D_s(h,l)*b = D_s(h*b,l*b), before carrying the evaluated digits. */
static Theorem numeral_digi_scale_derive(Symbol f,Symbol h,Symbol l,Symbol b) {
  Symbol mul=require_integer_mul(state);
  Theorem t=numeral_digi_product(f,h,l,b);
  return proof_trans(t,proof_symm(opened(f,term(mul,h,b),term(mul,l,b))));
}
static Theorem numeral_digi_scale(Symbol f,Symbol h,Symbol l,Symbol b) {
  ProofRecipe recipe={.name="numeral digiCons scale.v1",.arity=3,.equation=true,
    .derive_for=numeral_digi_scale_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,b);
}
/* At the same radix, a shift moves the high digit to the next radix. */
static Theorem numeral_digi_shift_same_derive(Symbol f,Symbol h,Symbol l,Symbol unused) {
  (void)unused;
  Symbol r=definition_numeral_digicons_radix(state,f),next=numeral_digi_next(f),mul=require_integer_mul(state);
  Theorem t=proof_congruence(mul,opened(f,h,l),proof_refl(r));
  t=proof_trans(t,numeral_shift_block(h,r,l));
  return proof_trans(t,proof_symm(opened(next,h,term(mul,l,r))));
}
static Theorem numeral_digi_shift_same(Symbol f,Symbol h,Symbol l) {
  numeral_digi_next(f);
  ProofRecipe recipe={.name="numeral digiCons radix shift.v1",.arity=2,.equation=true,
    .derive_for=numeral_digi_shift_same_derive,.parameter=f};
  return proof_recipe_apply(&recipe,h,l,Y);
}
static Theorem numeral_shift(NumeralProver *,NumeralNode *,NumeralNode *);
static Theorem numeral_digi_shift(NumeralProver *p,NumeralNode *a,NumeralNode *r) {
  NumeralNode *s=a->radix,*h=a->high,*l=a->low;Symbol f=a->constructor;
  if (a->rank==r->rank) {
    Theorem t=numeral_digi_shift_same(f,h->symbol,l->symbol);
    Theorem low=numeral_shift(p,l,r);
    NumeralNode *rr=numeral_node(p,un(p->square,r->symbol));Symbol next=numeral_digi_constructor(p,rr);
    t=proof_trans(t,proof_congruence(next,proof_refl(h->symbol),low));
    return proof_trans(t,numeral_digi_pack(p,h,rr,numeral_node(p,get_thm(low)->f)));
  }
  theory_require(a->rank>r->rank,"native smaller radix shift");
  Theorem t=numeral_digi_scale(f,h->symbol,l->symbol,r->symbol);
  Theorem high=numeral_shift(p,h,r),low=numeral_shift(p,l,r);
  t=proof_trans(t,proof_congruence(f,high,low));
  return proof_trans(t,numeral_digi_finish(p,numeral_node(p,get_thm(high)->f),s,numeral_node(p,get_thm(low)->f)));
}
/* Natural closure is conditional on all three factors/digits. The prepared
 * implication keeps the constructor folded when concrete facts are supplied. */
static Theorem numeral_digi_natural_derive(Symbol f,Symbol h,Symbol l,Symbol unused) {
  (void)unused;
  Symbol r=definition_numeral_digicons_radix(state,f);
  Symbol guard=and(un(nat,h),and(un(nat,r),un(nat,l)));
  Theorem high=logic_extract(guard,un(nat,h)),radix=logic_extract(guard,un(nat,r));
  Theorem value=natural_sum(natural_product(high,radix),logic_extract(guard,un(nat,l)));
  Theorem d=opened(f,h,l);
  return logic_rewrite_reverse(value,proof_congruence(nat,d,d));
}
static Theorem numeral_digi_natural(NumeralProver *p,NumeralNode *n) {
  ProofRecipe recipe={.name="numeral digiCons natural closure.v1",.arity=2,
    .derive_for=numeral_digi_natural_derive,.parameter=n->constructor};
  Theorem law=proof_recipe_apply(&recipe,n->high->symbol,n->low->symbol,Y);
  Theorem high=logic_from_truth(boolean.True,numeral_natural(p,n->high));
  Theorem radix=logic_from_truth(boolean.True,numeral_natural(p,n->radix));
  Theorem low=logic_from_truth(boolean.True,numeral_natural(p,n->low));
  Theorem facts=logic_close(bool_implications_conjoin(high,bool_implications_conjoin(radix,low)));
  facts=proof_trans(facts,fol_equal(get_thm(facts)->f,get_thm(law)->x));
  return bool_apply_implication(law,facts);
}
