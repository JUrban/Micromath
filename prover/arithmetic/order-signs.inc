/* Characterizations on naturals are consequences of the lattice order.
 * They are not used to establish the group, positive-part or lattice laws. */
static Theorem proposition_value(Theorem fact,bool positive) {
  Symbol guard=get_thm(fact)->x,p=get_thm(fact)->y;
  Theorem forward=proof_trans(opened(boolean.Impl,p,boolean.True),bool_or_true(neg(p)));
  forward=logic_from_truth(guard,proof_symm(forward));
  Theorem backward=logic_curry(logic_under(boolean.True,fact));
  Theorem result=logic_equivalence(forward,backward);
  if (!positive) {
    Symbol a=app(p,boolean.Not).x;
    result=logic_eq_argument(boolean.Not,result,boolean.False,false);
    result=logic_eq_transitive(guarded_exact(guard,proof_equation(proof_instantiate(boolean.involution,a,a))),result);
    result=logic_eq_transitive(result,guarded_exact(guard,bool_evaluate(neg(boolean.True))));
  }
  return result;
}
static Theorem natural_integer_identity(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  return bool_implication_transitive(bool_implication_transitive(number,int_natural_at(n)),normalize_case(to_int,integer,n,true));
}
static Theorem natural_zero_membership(Theorem number) {
  Symbol n=app(get_thm(number)->y,nat).x;
  Theorem ordinal=logic_and_left(logic_rewrite(number,opened(nat,n,n)));
  Theorem law=set_law("ordinal-zero-order",n,n);
  Symbol target=eq_value(set_in(boolean.False,n),neg(eq_value(n,boolean.False)));
  return bool_implication_transitive(ordinal,proof_as_application(law,boolean.Impl,get_thm(ordinal)->y,target));
}
static Theorem natural_successor_comparison(Theorem first,Theorem second) {
  Symbol a=app(get_thm(first)->y,nat).x,b=app(get_thm(second)->y,nat).x,succ=require_successor(state);
  Theorem oa=logic_and_left(logic_rewrite(first,opened(nat,a,a))),ob=logic_and_left(logic_rewrite(second,opened(nat,b,b)));
  Theorem law=set_law("ordinal-successor-comparison",a,b);
  Symbol target=eq_value(set_in(un(succ,a),un(succ,b)),set_in(a,b));
  return bool_implication_transitive(bool_implications_conjoin(oa,ob),proof_as_application(law,boolean.Impl,and(get_thm(oa)->y,get_thm(ob)->y),target));
}
/* Guarded normalization is only needed for the natural-order
 * characterizations. Positive-part addition uses direct rewrite chains. */
static Theorem comparison_rule_normal(Theorem rule) {
  ThmBody h=app(get_thm(rule)->y,equality_axioms.Eq);
  return logic_rewrite(rule,proof_congruence(equality_axioms.Eq,positive_group_normal(h.x),positive_group_normal(h.y)));
}
static Theorem comparison_rewrite_node(Symbol value,size_t count,const Theorem *rules) {
  for (size_t j=0;j<count;++j) {
    ThmBody h=app(get_thm(rules[j])->y,equality_axioms.Eq);
    if (h.x==value && h.x!=h.y) return rules[j];
  }
  ThmBody h;
  if (!group_head(value,to_nat,&h) && !group_head(value,require_integer_add(state),&h) &&
      !group_head(value,require_integer_sub(state),&h) && !group_head(value,require_integer_neg(state),&h) &&
      !group_head(value,to_int,&h)) return 0;
  Theorem a=comparison_rewrite_node(h.x,count,rules),b=h.x==h.y?a:comparison_rewrite_node(h.y,count,rules);
  if (!a && !b) return 0;
  Symbol guard=get_thm(rules[0])->x;
  if (!a) a=guarded_exact(guard,proof_refl(h.x));
  if (theory_node(h.f).unary) return named_congruence(h.f,a);
  if (!b) b=guarded_exact(guard,proof_refl(h.y));
  return binary_congruence(h.f,a,b);
}
static Theorem comparison_reduce(Symbol value,size_t count,const Theorem *rules) {
  Symbol guard=get_thm(rules[0])->x;
  Theorem result=guarded_exact(guard,positive_group_normal(value));
  for (unsigned i=0;i<16;++i) {
    Symbol before=app(get_thm(result)->y,equality_axioms.Eq).y;
    Theorem changed=comparison_rewrite_node(before,count,rules);
    if (!changed) return result;
    result=logic_eq_transitive(result,changed);
    Symbol next=app(get_thm(changed)->y,equality_axioms.Eq).y;
    result=logic_eq_transitive(result,guarded_exact(guard,positive_group_normal(next)));
    if (app(get_thm(result)->y,equality_axioms.Eq).y==before) return result;
  }
  theory_require(false,"natural comparison simplification cycle");return 0;
}
static Theorem natural_zero_less(Theorem number,bool zero_first) {
  Symbol n=app(get_thm(number)->y,nat).x,g=get_thm(number)->x,min=require_integer_min(state),a=zero_first?boolean.False:n,b=zero_first?n:boolean.False;
  number=logic_rewrite(number,fol_equal(get_thm(number)->y,un(nat,n)));
  Theorem fixed=bool_implication_transitive(number,normalize_case(to_nat,nat,n,true));
  fixed=logic_eq_transitive(fixed,logic_eq_symmetry(natural_integer_identity(number)));
  Theorem rules[]={comparison_rule_normal(fixed),comparison_rule_normal(natural_negative_part(number))};
  Theorem expanded=lattice_expand(term(min,a,b));
  Theorem m=logic_eq_transitive(guarded_exact(g,expanded),comparison_reduce(get_thm(expanded)->f,2,rules));
  ThmBody ends=app(get_thm(m)->y,equality_axioms.Eq);
  m=logic_eq_transitive(m,guarded_exact(g,group_equal(ends.y,boolean.False)));
  Theorem rhs=zero_first?natural_integer_identity(number):guarded_exact(g,normal_zero(to_int,integer,int_zero()));
  Theorem t=logic_eq_congruence(equality_axioms.Eq,m,rhs);
  t=logic_eq_argument(boolean.Not,t,boolean.False,false);
  t=logic_eq_transitive(guarded_exact(g,canonical_less(a,b)),t);
  Theorem last;
  if (zero_first) {last=eq_symmetric_values(boolean.False,n);last=proof_congruence(boolean.Not,last,last);}
  else {last=proof_congruence(boolean.Not,proof_equation_symm(eq_reflexive(boolean.False)),proof_equation_symm(eq_reflexive(boolean.False)));last=proof_trans(last,bool_evaluate(neg(boolean.True)));}
  return logic_eq_transitive(t,guarded_exact(g,last));
}
static Theorem arithmetic_all_intro(Symbol all,Theorem at) {
  Symbol witness=fol_witness(all,false);
  Theorem value=fol_evaluate(witness,fol_body(all,false));
  Theorem rounded=remove_rounds(get_thm(value)->f);
  at=logic_rewrite(at,fol_equal(get_thm(at)->y,get_thm(rounded)->f));
  return fol_all_intro(all,logic_rewrite_reverse(at,rounded));
}
static Symbol natural_comparison_all(Symbol n) {
  Symbol b=context.Bvar0,a=ctx_lift(n);
  return quant_all_implies(un(nat,b),eq_value(term(require_integer_less(state),a,b),set_in(a,b)));
}
static Theorem natural_comparison_step(Symbol n,Theorem number,Theorem hypothesis) {
  Symbol succ=require_successor(state),next=require_integer_successor(state),less=require_integer_less(state);
  Symbol sn=un(succ,n),all=natural_comparison_all(sn),m=fol_witness(all,false),natm=un(nat,m),guard=get_thm(number)->x,g=and(guard,natm),zero=eq_value(m,boolean.False);
  Symbol yes=and(g,zero),no=and(g,neg(zero)),p=set_bigunion(m);
  Theorem ny=logic_weaken(yes,number),my=logic_extract(yes,zero);
  Theorem left=argument_second(less,my,sn);
  left=logic_eq_transitive(left,natural_zero_less(successor_number(ny),false));
  Theorem right=logic_eq_argument(sets.In,my,sn,true);
  right=logic_eq_transitive(right,guarded_exact(yes,set_empty(sn)));
  Theorem first=logic_eq_transitive(left,logic_eq_symmetry(right));
  Theorem nn=logic_weaken(no,number),nm=logic_extract(no,natm),nz=logic_extract(no,neg(zero));
  Theorem predecessor=set_law("nat-predecessor",m,m);
  predecessor=proof_as_application(predecessor,boolean.Impl,and(natm,neg(zero)),and(un(nat,p),eq_value(un(succ,p),m)));
  predecessor=bool_implication_transitive(bool_implications_conjoin(nm,nz),predecessor);
  Theorem np=logic_and_left(predecessor),mp=logic_eq_symmetry(logic_and_right(predecessor));
  Theorem old=fol_all_eliminate(logic_weaken(no,hypothesis),p);
  old=logic_rewrite(old,remove_rounds(get_thm(old)->y));old=logic_apply(old,np);
  left=argument_second(less,mp,sn);
  Theorem step=binary_congruence(less,logic_eq_symmetry(natural_unary_branch(next,nn)),logic_eq_symmetry(natural_unary_branch(next,np)));
  Theorem successor_law=exact_arithmetic("int-less-successor",n,p),fold=proof_symm(opened(less,n,p));
  successor_law=proof_trans(successor_law,simplify(get_thm(successor_law)->f,1,&fold));
  step=logic_eq_transitive(step,guarded_exact(no,successor_law));
  left=logic_eq_transitive(left,step);
  left=logic_eq_transitive(left,old);
  right=logic_eq_argument(sets.In,mp,sn,true);
  right=logic_eq_transitive(right,natural_successor_comparison(nn,np));
  Theorem second=logic_eq_transitive(left,logic_eq_symmetry(right));
  return arithmetic_all_intro(all,logic_curry(arithmetic_cases(g,zero,first,second)));
}
static Theorem natural_comparison_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol less=require_integer_less(state);
  prepare_arithmetic("int-less-successor");prepare_set_theory("nat-predecessor");prepare_set_theory("ordinal-successor-comparison");
  ArithmeticFolds scope;arithmetic_folds_begin(&scope,less);
  Symbol all=natural_comparison_all(boolean.False),m=fol_witness(all,false),c=un(nat,m);
  Theorem base=natural_zero_less(logic_assume(c),true);
  base=logic_eq_transitive(base,logic_eq_symmetry(natural_zero_membership(logic_assume(c))));
  base=logic_close(arithmetic_all_intro(all,logic_from_truth(boolean.True,proof_equation(base))));
  Theorem every=natural_induction(natural_comparison_all(context.Bvar0),base,natural_comparison_step,less);
  Symbol guard=and(un(nat,a),un(nat,b));
  Theorem result=induction_case_at(every,a,logic_extract(guard,un(nat,a)),less);
  result=fol_all_eliminate(result,b);result=logic_rewrite(result,remove_rounds(get_thm(result)->y));
  result=logic_apply(result,logic_extract(guard,un(nat,b)));
  arithmetic_folds_end(&scope);return result;
}
static Theorem natural_less_comparison(Theorem first,Theorem second) {
  Symbol a=app(get_thm(first)->y,nat).x,b=app(get_thm(second)->y,nat).x;
  static const ProofRecipe r={.name="natural lattice order membership.v1",.arity=3,.derive=natural_comparison_derive};
  Theorem law=proof_recipe_apply(&r,a,b,Y);
  first=logic_rewrite(first,fol_equal(get_thm(first)->y,un(nat,a)));
  second=logic_rewrite(second,fol_equal(get_thm(second)->y,un(nat,b)));
  return bool_implication_transitive(bool_implications_conjoin(first,second),law);
}
static Theorem signed_natural_comparison(Theorem first,Theorem second,bool negative_a,bool negative_b) {
  Symbol a=app(get_thm(first)->y,nat).x,b=app(get_thm(second)->y,nat).x,guard=get_thm(first)->x;
  Symbol less=require_integer_less(state),minus=require_integer_neg(state);
  if (!negative_a&&!negative_b) return natural_less_comparison(first,second);
  Theorem na=natural_unary_branch(minus,first),nb=natural_unary_branch(minus,second);
  if (negative_a&&negative_b) {
    Theorem t=binary_congruence(less,logic_eq_symmetry(na),logic_eq_symmetry(nb));
    t=logic_eq_transitive(t,guarded_exact(guard,less_negate_at(a,b)));
    return logic_eq_transitive(t,natural_less_comparison(second,first));
  }
  if (!negative_a) {
    Theorem az=natural_zero_less(first,false),bz=natural_zero_less(second,false);
    Theorem az_false=logic_eq_argument(boolean.Not,az,boolean.False,false);
    az_false=logic_eq_transitive(az_false,guarded_exact(guard,bool_evaluate(neg(boolean.False))));
    Theorem az_fact=logic_eq_rewrite(logic_from_truth(guard,proof_refl(boolean.True)),logic_eq_symmetry(az_false));
    Theorem zero=exact_arithmetic("int-neg-zero",X,Y);
    Theorem folded=proof_symm(proof_congruence(less,zero,proof_refl(un(minus,b))));
    folded=proof_trans(folded,less_negate_at(boolean.False,b));
    Theorem bz_eq=logic_eq_transitive(guarded_exact(guard,folded),bz);
    Theorem bz_false=logic_eq_argument(boolean.Not,bz_eq,boolean.False,false);
    bz_false=logic_eq_transitive(bz_false,guarded_exact(guard,bool_evaluate(neg(boolean.False))));
    Theorem bz_fact=logic_eq_rewrite(logic_from_truth(guard,proof_refl(boolean.True)),logic_eq_symmetry(bz_false));
    Theorem denied=less_chain(az_fact,bz_fact,true);
    Theorem definition=canonical_less(a,un(minus,b));
    denied=logic_rewrite(denied,proof_congruence(boolean.Not,definition,definition));
    Theorem t=logic_eq_transitive(guarded_exact(guard,definition),proposition_value(denied,false));
    Theorem normal=argument_second(less,nb,a);
    return logic_eq_transitive(logic_eq_symmetry(normal),t);
  }
  Symbol ma=un(minus,a),p=eq_value(ma,b),za=eq_value(a,boolean.False),zb=eq_value(b,boolean.False),both=and(za,zb),local=and(guard,p);
  Theorem reverse=signed_natural_comparison(second,first,false,true);
  /* !less(b,-a) gives min(-a,b)=-a by commutativity. */
  Theorem reverse_sign=argument_second(less,na,b);
  reverse=logic_eq_transitive(reverse_sign,reverse);
  Theorem denied=logic_eq_argument(boolean.Not,reverse,boolean.False,false);
  denied=logic_eq_transitive(denied,guarded_exact(guard,bool_evaluate(neg(boolean.False))));
  denied=logic_eq_rewrite(logic_from_truth(guard,proof_refl(boolean.True)),logic_eq_symmetry(denied));
  Theorem selected=minimum_selected(b,ma,denied,false);
  selected=logic_eq_transitive(guarded_exact(guard,minimum_law("int-min-comm",ma,b)),selected);
  selected=logic_eq_transitive(selected,guarded_exact(guard,known_integer_normalized(ma)));
  Theorem lhs=logic_eq_congruence(equality_axioms.Eq,selected,natural_integer_identity(second));
  lhs=logic_eq_argument(boolean.Not,lhs,boolean.False,false);
  lhs=logic_eq_transitive(guarded_exact(guard,canonical_less(ma,b)),lhs);
  /* Equality between -a and b forces both natural magnitudes to zero. */
  Theorem e=logic_extract(local,p),x=logic_weaken(local,first),y=logic_weaken(local,second);
  x=logic_rewrite(x,fol_equal(get_thm(x)->y,un(nat,a)));y=logic_rewrite(y,fol_equal(get_thm(y)->y,un(nat,b)));
  Theorem yzero=logic_eq_transitive(logic_eq_symmetry(bool_implication_transitive(y,normalize_case(to_nat,nat,b,true))),named_congruence(to_nat,logic_eq_symmetry(e)));
  yzero=logic_eq_transitive(yzero,natural_negative_part(x));
  Theorem mzero=logic_eq_transitive(e,yzero),xzero=named_congruence(minus,mzero);
  xzero=logic_eq_transitive(guarded_exact(local,proof_symm(exact_arithmetic("int-neg-involution",a,a))),xzero);
  xzero=logic_eq_transitive(logic_eq_symmetry(natural_integer_identity(x)),xzero);
  xzero=logic_eq_transitive(xzero,guarded_exact(local,exact_arithmetic("int-neg-zero",X,Y)));
  Theorem forward=logic_curry(bool_implications_conjoin(xzero,yzero));
  Symbol backguard=and(guard,both);
  Theorem back=named_congruence(minus,logic_extract(backguard,za));
  back=logic_eq_transitive(back,guarded_exact(backguard,exact_arithmetic("int-neg-zero",X,Y)));
  back=logic_eq_transitive(back,logic_eq_symmetry(logic_extract(backguard,zb)));
  Theorem iff=logic_equivalence(forward,logic_curry(back));
  iff=logic_eq_argument(boolean.Not,iff,boolean.False,false);
  lhs=logic_eq_transitive(lhs,iff);
  Theorem represented=argument_first(less,na,b);
  return logic_eq_transitive(logic_eq_symmetry(represented),lhs);
}
