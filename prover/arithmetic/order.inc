static Theorem less_pair_law(const char *name,Symbol a,Symbol b);
static Theorem less_chain(Theorem first,Theorem second,bool negative);
/* Order is defined by min: less(a,b) = !eq(min(a,b),toInt(b)).
 * Its laws follow from the already proved lattice equations. */
/* Max laws are transported through exact negation duality. */
static Theorem negate_equation(Theorem t) {
  return proof_congruence(require_integer_neg(state),t,t);
}
static Theorem minimum_law(const char *name,Symbol a,Symbol b) {
  Symbol op=require_integer_min(state);
  Theorem t=exact_arithmetic(name,a,b);
  if ((!strcmp(name,"int-min-comm") || !strcmp(name,"int-min-idempotent")) &&
      get_thm(t)->out!=term(op,a,!strcmp(name,"int-min-idempotent")?a:b))
    t=proof_trans(opened(op,a,!strcmp(name,"int-min-idempotent")?a:b),t);
  return t;
}
static Theorem maximum_negated_derive(Symbol max,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol min=require_integer_min(state),minus=require_integer_neg(state);
  (void)exact_arithmetic("int-neg-involution",X,Y);
  (void)fol_prove_unary(minus);
  Symbol m=term(min,un(minus,a),un(minus,b));
  Theorem t=negate_equation(opened(max,a,b));
  t=group_chain(t,exact_arithmetic("int-neg-involution",m,m));
  return group_chain(t,known_integer_normalized(m));
}
static Theorem maximum_negated(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="integer max negation duality.v3",.arity=2,.equation=true,.parameter=require_integer_max(state),.derive_for=maximum_negated_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem minimum_negated_derive(Symbol min,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Symbol max=require_integer_max(state),minus=require_integer_neg(state);
  Theorem t=opened(max,un(minus,a),un(minus,b));
  Theorem inputs=proof_congruence(min,exact_arithmetic("int-neg-involution",a,a),exact_arithmetic("int-neg-involution",b,b));
  inputs=proof_trans(inputs,normalized_argument(min,a,un(to_int,b),false));
  inputs=proof_trans(inputs,normalized_argument(min,a,b,true));
  return proof_symm(proof_trans(t,negate_equation(inputs)));
}
static Theorem minimum_negated(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="integer min negation duality.v3",.arity=2,.equation=true,.parameter=require_integer_min(state),.derive_for=minimum_negated_derive};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem maximum_idempotent(void) {
  Symbol max=require_integer_max(state),minus=require_integer_neg(state),n=un(minus,X);
  Theorem t=opened(max,X,X);
  Theorem inner=minimum_law("int-min-idempotent",n,n);
  t=proof_trans(t,negate_equation(inner));
  t=proof_trans(t,normalized_unary(minus,n));
  return eq_introduce(proof_trans(t,exact_arithmetic("int-neg-involution",X,X)));
}
static Theorem maximum_commutative(void) {
  Symbol max=require_integer_max(state),min=require_integer_min(state),minus=require_integer_neg(state);
  Theorem commute=minimum_law("int-min-comm",X,Y);
  FolOperator ops[]={{minus,0,1},{min,0,2}};
  FolFold folds[2];fol_operators_begin(folds,2,ops);
  Theorem inside=proof_equation(proof_template_instantiate(commute,un(minus,X),un(minus,Y)));
  Theorem t=group_chain(opened(max,X,Y),negate_equation(inside));
  t=group_chain(t,proof_symm(opened(max,Y,X)));
  fol_operators_end(folds,2);
  return eq_introduce(t);
}
static Theorem maximum_associative(void) {
  Symbol max=require_integer_max(state),min=require_integer_min(state),minus=require_integer_neg(state);
  (void)minimum_law("int-min-assoc",X,Y);
  (void)fol_prove_unary(minus);
  Symbol a=boolean.P0,b=boolean.P1,c=Y,na=un(minus,a),nb=un(minus,b),nc=un(minus,c);
  Theorem left=opened(max,term(max,a,b),c);
  Theorem inner=proof_congruence(min,maximum_negated(a,b),proof_refl(nc));
  inner=group_chain(inner,minimum_law("int-min-assoc",term(boolean.Pair,na,nb),nc));
  left=group_chain(left,negate_equation(inner));
  Theorem right=opened(max,a,term(max,b,c));
  right=group_chain(right,negate_equation(proof_congruence(min,proof_refl(na),maximum_negated(b,c))));
  return eq_introduce(group_chain(left,proof_symm(right)));
}
static Theorem maximum_absorption(void) {
  Symbol max=require_integer_max(state),min=require_integer_min(state),minus=require_integer_neg(state);
  (void)minimum_law("int-min-absorption",X,Y);
  (void)fol_prove_unary(minus);
  Symbol na=un(minus,X),nb=un(minus,Y);
  Theorem t=opened(max,X,term(min,X,Y));
  Theorem inner=proof_congruence(min,proof_refl(na),minimum_negated(X,Y));
  Theorem law=minimum_law("int-min-absorption",na,nb);
  if (get_thm(inner)->f!=get_thm(law)->out)
    inner=group_chain(inner,proof_congruence(min,proof_refl(na),opened(max,na,nb)));
  inner=group_chain(inner,law);
  t=group_chain(t,negate_equation(inner));
  t=group_chain(t,normalized_unary(minus,na));
  return eq_introduce(group_chain(t,exact_arithmetic("int-neg-involution",X,X)));
}

static Theorem canonical_less(Symbol a,Symbol b) {
  Theorem t=opened(require_integer_less(state),a,b),fold=proof_symm(opened(require_integer_min(state),a,b));
  return proof_trans(t,simplify(get_thm(t)->f,1,&fold));
}
/* !less(a,b) is exactly min(a,b)=N(b). */
static Theorem nonstrict_definition(Symbol a,Symbol b) {
  Theorem d=canonical_less(a,b);
  Symbol e=eq_value(term(require_integer_min(state),a,b),un(to_int,b));
  return proof_trans(proof_congruence(boolean.Not,d,d),proof_equation_symm(proof_instantiate(boolean.involution,e,Y)));
}
static Theorem minimum_selected(Symbol a,Symbol b,Theorem condition,bool strict) {
  Symbol guard=get_thm(condition)->x,m=term(require_integer_min(state),a,b),ea=eq_value(m,un(to_int,a)),eb=eq_value(m,un(to_int,b));
  if (!strict) return logic_rewrite(condition,nonstrict_definition(a,b));
  Theorem denied=logic_rewrite(condition,canonical_less(a,b));
  Theorem disjunction=logic_from_truth(guard,proof_equation(minimum_total(a,b)));
  Symbol yes=and(guard,ea),no=and(guard,eb);
  return logic_or_cases(disjunction,logic_extract(yes,ea),logic_contradiction(logic_extract(no,eb),logic_weaken(no,denied),ea));
}

static Theorem less_irreflexive(void) {
  Theorem t=nonstrict_definition(X,X),m=minimum_law("int-min-idempotent",X,X);
  Theorem e=proof_congruence(equality_axioms.Eq,m,proof_refl(un(to_int,X)));
  t=proof_trans(t,e);
  return proof_trans(proof_equation(eq_reflexive(un(to_int,X))),proof_symm(t));
}

static Theorem less_asymmetric(void) {
  Symbol less=require_integer_less(state),a=term(less,X,Y),b=term(less,Y,X),guard=and(a,b);
  Theorem equality=minimum_selected(Y,X,logic_extract(guard,b),true);
  equality=logic_eq_transitive(guarded_exact(guard,minimum_law("int-min-comm",X,Y)),equality);
  return logic_refute(equality,logic_rewrite(logic_extract(guard,a),canonical_less(X,Y)));
}

static Theorem less_comparison(void) {
  Symbol less=require_integer_less(state),a=term(less,X,Y),b=term(less,Y,X),e=eq_value(un(to_int,X),un(to_int,Y));
  Symbol tail=term(boolean.Or,e,b),guard=neg(a),yes=and(guard,b),no=and(guard,neg(b));
  Theorem first=logic_or_intro(logic_assume(a),tail,false);
  Theorem right=logic_or_intro(logic_or_intro(logic_extract(yes,b),e,true),a,true);
  Theorem x=minimum_selected(Y,X,logic_extract(no,neg(b)),false);
  x=logic_eq_transitive(guarded_exact(no,minimum_law("int-min-comm",X,Y)),x);
  Theorem y=minimum_selected(X,Y,logic_extract(no,guard),false);
  Theorem equal=logic_eq_transitive(logic_eq_symmetry(x),y);
  equal=logic_or_intro(logic_or_intro(equal,b,false),a,true);
  return both_cases(a,first,arithmetic_cases(guard,b,right,equal));
}

static Theorem less_normalized_derive(Symbol operator,Symbol a,Symbol b,Symbol unused) {
  (void)operator;(void)unused;
  Symbol min=require_integer_min(state),eq=equality_axioms.Eq;
  Theorem m=normalized_argument(min,un(to_int,a),b,true);
  m=group_chain(m,normalized_argument(min,a,b,false));
  Theorem e=proof_congruence(eq,m,exact_arithmetic("to-int-idempotent",b,b));
  Theorem t=group_chain(canonical_less(un(to_int,a),un(to_int,b)),proof_congruence(boolean.Not,e,e));
  return group_chain(t,proof_symm(canonical_less(a,b)));
}
static Theorem less_normalized(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="integer order normalized arguments.v2",.arity=2,.equation=true,.parameter=require_integer_less(state),.derive_for=less_normalized_derive};
  return proof_recipe_apply(&r,a,b,Y);
}

static Theorem less_transitive(void) {
  Symbol less=require_integer_less(state),a=boolean.P0,b=boolean.P1,c=Y;
  Symbol ab=term(less,a,b),bc=term(less,b,c),ac=term(less,a,c),guard=and(ab,bc),local=and(guard,neg(ac));
  Theorem asym=less_pair_law("int-less-asymmetric",b,c);
  asym=proof_trans(asym,bool_not_and(bc,term(less,c,b)));
  asym=proof_trans(asym,proof_symm(opened(boolean.Impl,bc,neg(term(less,c,b)))));
  asym=proof_as_application(asym,boolean.Impl,bc,neg(term(less,c,b)));
  Theorem cb=bool_implication_transitive(logic_extract(local,bc),asym);
  Theorem denied=less_chain(logic_extract(local,neg(ac)),cb,true);
  Theorem impossible=logic_contradiction(logic_extract(local,ab),denied,boolean.False);
  Theorem result=logic_curry(impossible);
  Theorem end=proof_trans(opened(boolean.Impl,neg(ac),boolean.False),bool_or_false(neg(neg(ac))));
  end=proof_trans(end,proof_equation_symm(proof_instantiate(boolean.involution,ac,Y)));
  return logic_rewrite(result,end);
}

/* Keep raw comparator aliases folded when instantiating a two-variable law. */
static Theorem less_pair_law(const char *name,Symbol a,Symbol b) {
  Symbol op=require_integer_less(state);
  Theorem result=arith_law(name,a,b);
  Theorem folds[]={proof_symm(opened(op,a,b)),proof_symm(opened(op,b,a))};
  return proof_trans(result,simplify(get_thm(result)->f,2,folds));
}
static Theorem less_chain(Theorem first,Theorem second,bool negative) {
  Symbol op=require_integer_less(state),p=get_thm(first)->y,q=get_thm(second)->y;
  if (negative) { p=app(p,boolean.Not).x; q=app(q,boolean.Not).x; }
  ThmBody ab=app(p,op),bc=app(q,op);
  theory_require(ab.y==bc.x,"order chain middle argument");
  Theorem law=arith_law(negative?"int-not-less-transitive":"int-less-transitive",term(boolean.Pair,ab.x,ab.y),bc.y);
  Symbol conclusion=term(op,ab.x,bc.y); if (negative) conclusion=neg(conclusion);
  return bool_implication_transitive(bool_implications_conjoin(first,second),proof_as_application(law,boolean.Impl,and(get_thm(first)->y,get_thm(second)->y),conclusion));
}
/* Equality of normalized values transports a comparison without requiring
 * the original inputs themselves to be integers. */
static Theorem less_equal_argument(Symbol a,Symbol b,Symbol fixed,Theorem equality,bool second) {
  Symbol op=require_integer_less(state),guard=get_thm(equality)->x;
  Theorem result=guarded_exact(guard,proof_symm(second?less_normalized(fixed,a):less_normalized(a,fixed)));
  Theorem middle=second?argument_second(op,equality,un(to_int,fixed)):argument_first(op,equality,un(to_int,fixed));
  result=logic_eq_transitive(result,middle);
  return logic_eq_transitive(result,guarded_exact(guard,second?less_normalized(fixed,b):less_normalized(b,fixed)));
}
static Theorem not_less_transitive(void) {
  Symbol less=require_integer_less(state),min=require_integer_min(state),a=boolean.P0,b=boolean.P1,c=Y;
  Symbol ab=neg(term(less,a,b)),bc=neg(term(less,b,c)),guard=and(ab,bc);
  Theorem first=minimum_selected(a,b,logic_extract(guard,ab),false);
  Theorem second=minimum_selected(b,c,logic_extract(guard,bc),false);
  Theorem t=guarded_exact(guard,proof_symm(normalized_argument(min,a,c,true)));
  t=logic_eq_transitive(t,argument_second(min,logic_eq_symmetry(second),a));
  t=logic_eq_transitive(t,guarded_exact(guard,proof_symm(minimum_law("int-min-assoc",term(boolean.Pair,a,b),c))));
  t=logic_eq_transitive(t,argument_first(min,first,c));
  t=logic_eq_transitive(t,guarded_exact(guard,normalized_argument(min,b,c,false)));
  t=logic_eq_transitive(t,second);
  return logic_rewrite_reverse(t,nonstrict_definition(a,c));
}

static Theorem less_zero_one(void) {
  Symbol zero=boolean.False,one=un(require_successor(state),zero),min=require_integer_min(state);
  Theorem number=successor_number(logic_from_truth(boolean.True,nat_zero()));
  Theorem rule=positive_exact_normal(positive_exact(logic_close(natural_negative_part(number))));
  Theorem m=lattice_equal(term(min,zero,one),zero,1,&rule);
  Theorem e=proof_congruence(equality_axioms.Eq,m,known_integer_normalized(one));
  e=proof_trans(e,eq_symmetric_values(zero,one));
  Theorem t=proof_trans(canonical_less(zero,one),proof_congruence(boolean.Not,e,e));
  return proof_trans(align(set_law("successor-nonzero",zero,zero),neg(eq_value(one,zero))),proof_symm(t));
}
