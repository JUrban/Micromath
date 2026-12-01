/* Integration layer: the cardinal theory stays independent of lists. */
static Theorem cardinal(const char *name, Symbol a, Symbol b) {
  return cardinal_truth(state, name, a, b);
}
static Theorem cardinal_use(const char *name, Symbol a, Symbol b, Theorem p) {
  return use_truth(cardinal(name, a, b), p);
}
static Theorem natural_finite(Symbol n, Theorem nn) {
  Theorem same =
      bool_implication_transitive(nn, cardinal_natural_value(state, n));
  Theorem result = fol_eq_rewrite_bounded(
      nn, map(require_natural(state), logic_eq_symmetry(same)), NULL);
  return fol_rewrite_reverse(result, opened(require_finite(state), n, n));
}
static Theorem normalized_list_finite_premise(Symbol x) {
  Theorem lv = logic_from_truth(boolean.True, truth("to-list-valid", x, x));
  Theorem domain = under(boolean.True, length_def(x));
  Theorem nf = natural_finite(len(x), length_nat(x, boolean.True));
  nf = fol_eq_rewrite_bounded(nf, map(require_finite(state), domain), NULL);
  return bool_implications_conjoin(logic_and_left(list_parts(norm(x), lv)), nf);
}
static Theorem list_finite(void) {
  return logic_close(cardinal_use("finite-function", norm(X), norm(X),
                                  normalized_list_finite_premise(X)));
}
static Theorem list_image_finite(void) {
  return logic_close(cardinal_use("finite-function-image", norm(X), norm(X),
                                  normalized_list_finite_premise(X)));
}
static Theorem list_cardinality(void) {
  Theorem lv = logic_from_truth(boolean.True, truth("to-list-valid", X, X));
  Theorem same = cardinal_use("function-cardinality", norm(X), norm(X),
                              logic_and_left(list_parts(norm(X), lv)));
  same = equal_chain(same, map(require_cardinality(state),
                               under(boolean.True, proof_symm(length_def(X)))));
  same = equal_chain(
      same, bool_implication_transitive(length_nat(X, boolean.True),
                                        cardinal_natural_value(state, len(X))));
  return logic_close(same);
}
static Theorem list_image_cardinality(void) {
  Theorem bound = cardinal_use("finite-function-image-cardinality", norm(X),
                               norm(X), normalized_list_finite_premise(X));
  Theorem size = equal_chain(
      map(require_cardinality(state),
          under(boolean.True, proof_symm(length_def(X)))),
      bool_implication_transitive(length_nat(X, boolean.True),
                                  cardinal_natural_value(state, len(X))));
  return logic_close(fol_eq_rewrite_bounded(
      bound,
      arg(sets.Subset, size,
          unary(require_cardinality(state), fun_image(norm(X))), true),
      NULL));
}
static Theorem list_injective_range_count(void){
  Symbol w=norm(X),inj=require_injective_function(state),g=unary(inj,w),n=len(X),b=context.Bvar0;
  Symbol domain=fun_domain(w),range=fun_image(w),card=require_cardinality(state);
  Symbol operators[]={inj,require_function_domain(state),require_function_image(state),require_function(state),require_relation(state),require_inverse(state)};
  FolFold raw[sizeof(operators)/sizeof(*operators)];
  for(unsigned i=0;i<sizeof(operators)/sizeof(*operators);++i)fol_unfold_begin(&raw[i],operators[i]);
  Theorem bijection=proof_equation(cardinal_bijection_cardinality(state,domain,range,w));
  Theorem fixed=bool_implications_conjoin(under(g,proof_refl(domain)),under(g,proof_refl(range)));
  Theorem equal=use_truth(bijection,bool_implications_conjoin(logic_assume(g),fixed));
  Theorem finite=logic_from_truth(g,truth("list-image-finite",X,Y));
  Theorem native=cardinal_use("finite-cardinality",range,Y,finite);
  Theorem dom=fol_object_congruence(under(g,proof_symm(length_def(X))),unary(card,b));
  Theorem length=bool_implication_transitive(length_nat(X,g),cardinal_natural_value(state,n));
  Theorem result=equal_chain(equal_chain(equal_chain(native,logic_eq_symmetry(equal)),dom),length);
  for(unsigned i=sizeof(operators)/sizeof(*operators);i-->0;)fol_fold_end(&raw[i]);
  return result;
}
/* Keep witness evaluation compact without globally registering graph predicates
 * as recipe constructors: callers retain the ordinary function API. */
static Theorem list_enumeration_witness(Theorem exists) {
  Symbol ops[] = {require_function(state), require_injective_function(state),
                  require_function_domain(state),
                  require_function_image(state)};
  FolFold folds[4];
  for (unsigned i = 0; i < 4; ++i)
    fol_fold_begin(folds + i, ops[i]);
  Theorem result = fol_exists_eliminate(exists);
  fol_operators_end(folds, 4);
  return result;
}
static Theorem list_enumeration_intro(Symbol body, Symbol witness,
                                      Theorem facts) {
  Symbol ops[] = {require_function(state), require_injective_function(state),
                  require_function_domain(state),
                  require_function_image(state)};
  FolFold folds[4];
  for (unsigned i = 0; i < 4; ++i)
    fol_fold_begin(folds + i, ops[i]);
  Theorem result = fol_exists_intro(body, witness, facts);
  fol_operators_end(folds, 4);
  return result;
}
static Theorem finite_list_enumeration(void) {
  Symbol finite = require_finite(state), card = require_cardinality(state),
         g = unary(finite, X), n = unary(card, X);
  Theorem natural = fol_rewrite(logic_assume(g), opened(finite, X, X));
  Theorem props = logic_from_truth(g, cardinal("cardinality-valid", X, X)),
          eqp = logic_and_right(props);
  eqp = fol_eq_rewrite_bounded(
      eqp, logic_from_truth(g, cardinal("equipotence-symmetric", X, n)), NULL);
  eqp = fol_rewrite(eqp, opened(require_equipotent(state), n, X));
  Symbol f = fol_witness(get_thm(eqp)->y, true);
  Theorem witness = list_enumeration_witness(eqp),
          inj = logic_and_left(witness), rest = logic_and_right(witness),
          domain = logic_and_left(rest), range = logic_and_right(rest);
  natural = fol_eq_rewrite_bounded(
      natural, map(require_natural(state), logic_eq_symmetry(domain)), NULL);
  Theorem list = make_list(
              f,
              logic_and_left(fol_rewrite(
                  inj, opened(require_injective_function(state), f, f))),
              natural),
          length = equal_chain(valid_length_at(f, list), domain);
  Symbol sym = definition_require(
             state, &list_challenge("finite-list-enumeration")->recipe),
         ex = app(get_thm(opened(sym, X, Y))->f, boolean.Impl).y;
  return list_enumeration_intro(
      ex, f,
      bool_implications_conjoin(
          list, bool_implications_conjoin(
                    inj, bool_implications_conjoin(length, range))));
}
static Theorem finite_list_image(void) {
  Symbol sym =
      definition_require(state, &list_challenge("finite-list-image")->recipe);
  ThmBody eq = app(get_thm(opened(sym, X, Y))->f, equality_axioms.Eq);
  Theorem enumeration =
      use("finite-list-enumeration", X, X, logic_assume(eq.x));
  Symbol f = fol_witness(get_thm(enumeration)->y, true);
  Theorem parts = list_enumeration_witness(enumeration),
          forward = list_enumeration_intro(
              eq.y, f,
              bool_implications_conjoin(
                  logic_and_left(parts),
                  logic_and_right(logic_and_right(logic_and_right(parts)))));
  f = fol_witness(eq.y, true);
  parts = list_enumeration_witness(logic_assume(eq.y));
  Theorem fixed = use("to-list-identity", f, f, logic_and_left(parts)),
          fin = logic_from_truth(eq.y, truth("list-image-finite", f, f));
  fin = fol_eq_rewrite_bounded(
      fin,
      map(require_finite(state), map(require_function_image(state), fixed)),
      NULL);
  fin = fol_eq_rewrite_bounded(
      fin, map(require_finite(state), logic_and_right(parts)), NULL);
  return proof_equation(eq_introduce(
      bool_implies_antisymm(match(forward, eq.y), match(fin, eq.x))));
}
static void finite_list_dependencies(const char *name) {
  if(!strcmp(name,"list-injective-range-count")){
    (void)require_list_theorem(state,list_challenge("list-image-finite"));
    (void)require_list_theorem(state,list_challenge("list-length-natural"));
    (void)require_cardinal_theorem(state,cardinal_challenge("finite-cardinality"));
    (void)cardinal_bijection_cardinality(state,X,Y,X);
    (void)cardinal_natural_value(state,X);
  }
  if (!strcmp(name, "list-finite") || !strcmp(name, "list-image-finite") ||
      !strcmp(name, "list-image-cardinality")) {
    require_list_theorem(state, list_challenge("to-list-valid"));
    require_list_theorem(state, list_challenge("list-length-natural"));
    require_cardinal_theorem(state, cardinal_challenge("natural-cardinality"));
    require_arithmetic_theorem(state, arithmetic_challenge("to-nat-identity"));
    require_cardinal_theorem(
        state,
        cardinal_challenge(!strcmp(name, "list-finite") ? "finite-function"
                           : !strcmp(name, "list-image-finite")
                               ? "finite-function-image"
                               : "finite-function-image-cardinality"));
  }
  if (!strcmp(name, "list-cardinality")) {
    require_list_theorem(state, list_challenge("to-list-valid"));
    require_list_theorem(state, list_challenge("list-length-natural"));
    require_cardinal_theorem(state, cardinal_challenge("function-cardinality"));
    require_cardinal_theorem(state, cardinal_challenge("natural-cardinality"));
    require_arithmetic_theorem(state, arithmetic_challenge("to-nat-identity"));
  }
  if (!strcmp(name, "finite-list-enumeration")) {
    require_cardinal_theorem(state, cardinal_challenge("cardinality-valid"));
    require_cardinal_theorem(state,
                             cardinal_challenge("equipotence-symmetric"));
    require_list_theorem(state, list_challenge("list-length-valid"));
  }
  if (!strcmp(name, "finite-list-image")) {
    require_list_theorem(state, list_challenge("finite-list-enumeration"));
    require_list_theorem(state, list_challenge("list-image-finite"));
    require_list_theorem(state, list_challenge("to-list-identity"));
  }
}
