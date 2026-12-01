/* Function/cardinality interfaces. Lists specialize these without introducing
 * a second graph representation or a second enumeration construction. */
static Symbol cf_finite(Symbol a) { return unary(require_finite(state), a); }
static Theorem cf_truth(const char *name, Symbol a, Symbol b) {
  const DefinitionChallenge *c = cardinal_challenge(name);
  Symbol sym = definition_require(state, &c->recipe);
  return formula_fact(c, require_cardinal_theorem, a, b,
                      get_thm(opened(sym, a, b))->f);
}
static Theorem cf_use(const char *name, Symbol a, Symbol b, Theorem premise) {
  return fol_apply_bounded(
      logic_from_truth(get_thm(premise)->x, cf_truth(name, a, b)), premise,
      NULL);
}
static Theorem cf_under(Symbol g, Theorem eq) {
  return logic_from_truth(g, proof_equation(eq_introduce(eq)));
}
static ThmBody cf_app(Symbol x, Symbol op) {
  ThmBody d = *get_thm(theory_node(x).definition);
  theory_require(d.f == op, "finite function shape");
  return d;
}
static Theorem cf_chain(Theorem a, Theorem b) {
  ThmBody x = cf_app(get_thm(a)->y, equality_axioms.Eq),
          y = cf_app(get_thm(b)->y, equality_axioms.Eq);
  return logic_eq_transitive(a, matched(b, eq_value(x.y, y.y)));
}
static Theorem function_domain_equipotent(void) {
  Symbol f = X, g = fun_function(f), body = unary(boolean.P0, context.Bvar0),
         map = fun_graph(state, f, body),
         all = fun_graph_injectivity_predicate(f, body),
         w = fol_witness(all, false), a = unary(boolean.P0, w),
         b = unary(boolean.P1, w);
  ThmBody at = cf_app(get_thm(fol_evaluate(w, fol_body(all, false)))->f,
                      boolean.Impl),
          inner = cf_app(at.y, boolean.Impl);
  Symbol h = and(and(g, at.x), inner.x);
  Theorem given = logic_assume(h), keys = logic_and_right(given),
          members = logic_and_right(logic_and_left(given)),
          ff = logic_weaken(h, logic_assume(g));
  Theorem left = bool_implication_transitive(
              bool_implications_conjoin(ff, logic_and_left(members)),
              fun_edge_description(f, a)),
          right = bool_implication_transitive(
              bool_implications_conjoin(ff, logic_and_right(members)),
              fun_edge_description(f, b));
  Symbol edge =
      term(boolean.Pair, context.Bvar0, fun_apply(ctx_lift(f), context.Bvar0));
  Theorem same = fol_object_congruence(keys, edge);
  same = cf_chain(left, cf_chain(same, logic_eq_symmetry(right)));
  Theorem injective = fol_apply_bounded(
      logic_from_truth(g, proof_equation(fun_graph_injective(state, f, body))),
      fol_all_intro(all, logic_curry(logic_curry(same))), NULL);
  Theorem dom = logic_from_truth(
              g, proof_equation(fun_graph_domain(state, f, body))),
          range = logic_from_truth(
              g, proof_equation(fun_graph_range(state, f, body)));
  range = fol_eq_rewrite_bounded(
      range,
      logic_eq_argument(
          equality_axioms.Eq,
          cf_under(g, proof_symm(opened(require_function_domain(state), f, f))),
          fun_image(map), true),
      NULL);
  return equipotent_intro(
      f, fun_domain(f), map,
      bool_implications_conjoin(injective,
                                bool_implications_conjoin(dom, range)));
}
static Theorem function_cardinality(void) {
  Theorem eqp =
      cf_use("function-domain-equipotent", X, X, logic_assume(fun_function(X)));
  return cf_use("cardinality-invariant", X, fun_domain(X), eqp);
}
static Theorem finite_function(void) {
  Symbol g = and(fun_function(X), cf_finite(fun_domain(X)));
  Theorem given = logic_assume(g),
          eq = cf_use("function-cardinality", X, X, logic_and_left(given));
  Theorem natural =
      fol_rewrite(logic_and_right(given),
                  opened(require_finite(state), fun_domain(X), fun_domain(X)));
  natural = fol_eq_rewrite_bounded(
      natural,
      fol_object_congruence(logic_eq_symmetry(eq),
                            unary(require_natural(state), context.Bvar0)),
      NULL);
  return fol_rewrite_reverse(natural, opened(require_finite(state), X, X));
}
static Theorem finite_function_image(void) {
  Symbol g = and(fun_function(X), cf_finite(fun_domain(X))),
         body = fun_apply(ctx_lift(X), context.Bvar0);
  Theorem given = logic_assume(g),
          range = bool_implication_transitive(logic_and_left(given),
                                              fun_range_evaluation(X));
  Theorem finite =
      cf_use("finite-image", fun_domain(X), body, logic_and_right(given));
  return fol_eq_rewrite_bounded(
      finite,
      fol_object_congruence(logic_eq_symmetry(range),
                            unary(require_finite(state), context.Bvar0)),
      NULL);
}
/* Choose one source for each image value. The section graph is injective,
 * so its range is an equipotent subset of the source. */
static Theorem finite_image_cardinality(void) {
  Symbol a = X, body = Y, g = cf_finite(a), im = set_image(a, body),
         b = context.Bvar0;
  Symbol shifted = ctx_comp(body, ctx_keep(context.Tail));
  Symbol pred = and(set_in(b, ctx_lift(ctx_lift(a))),
                    eq_value(ctx_lift(b), shifted)),
         choose = quant_choice(pred), section = set_image(im, choose),
         map = fun_graph(state, im, choose);
  Symbol all = fun_graph_injectivity_predicate(im, choose),
         w = fol_witness(all, false), u = unary(boolean.P0, w),
         v = unary(boolean.P1, w);
  ThmBody at = cf_app(get_thm(fol_evaluate(w, fol_body(all, false)))->f,
                      boolean.Impl),
          inner = cf_app(at.y, boolean.Impl);
  Symbol h = and(and(g, at.x), inner.x);
  Theorem members = logic_and_right(logic_and_left(logic_assume(h))),
          selected[2];
  Symbol points[] = {u, v};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem member = i ? logic_and_right(members) : logic_and_left(members);
    Theorem origin =
        fol_rewrite(member, set_image_membership(points[i], a, body));
    origin = fol_exists_eliminate(origin);
    Symbol chosen = get_thm(fol_value(points[i], choose))->f;
    selected[i] =
        matched(origin, and(set_in(chosen, a),
                            eq_value(points[i], ctx_let(chosen, body))));
  }
  Theorem equal = fol_object_congruence(logic_and_right(logic_assume(h)), body);
  equal = cf_chain(
      logic_and_right(selected[0]),
      cf_chain(equal, logic_eq_symmetry(logic_and_right(selected[1]))));
  Theorem inj = fol_apply_bounded(
      logic_from_truth(g,
                       proof_equation(fun_graph_injective(state, im, choose))),
      fol_all_intro(all, logic_curry(logic_curry(equal))), NULL);
  Theorem eqp = equipotent_intro(
      im, section, map,
      bool_implications_conjoin(
          inj, bool_implications_conjoin(
                   logic_from_truth(
                       g, proof_equation(fun_graph_domain(state, im, choose))),
                   logic_from_truth(g, proof_equation(fun_graph_range(
                                           state, im, choose))))));
  Symbol p = set_subset_witness(section, a);
  h = and(g, set_in(p, section));
  Theorem origin = fol_rewrite(logic_and_right(logic_assume(h)),
                               set_image_membership(p, im, choose));
  Symbol z = fol_witness(get_thm(origin)->y, true);
  origin = fol_exists_eliminate(origin);
  Theorem source = fol_exists_eliminate(
      fol_rewrite(logic_and_left(origin), set_image_membership(z, a, body)));
  Symbol chosen = get_thm(fol_value(z, choose))->f;
  source = matched(source,
                   and(set_in(chosen, a), eq_value(z, ctx_let(chosen, body))));
  Theorem member = fol_eq_rewrite_bounded(
      logic_and_left(source),
      logic_eq_argument(sets.In, logic_eq_symmetry(logic_and_right(origin)), a,
                        false),
      NULL);
  Theorem subset = set_subset_intro(section, a, logic_curry(member));
  Theorem bound = cf_use("finite-subset-cardinality", section, a,
                         bool_implications_conjoin(logic_assume(g), subset)),
          cards = cf_use("cardinality-invariant", im, section, eqp);
  return fol_eq_rewrite_bounded(
      bound,
      fol_object_congruence(
          logic_eq_symmetry(cards),
          set_subset(context.Bvar0, ctx_lift(cardinality(a)))),
      NULL);
}
static Theorem finite_function_image_cardinality(void) {
  Symbol g = and(fun_function(X), cf_finite(fun_domain(X))),
         body = fun_apply(ctx_lift(X), context.Bvar0);
  Theorem given = logic_assume(g),
          range = bool_implication_transitive(logic_and_left(given),
                                              fun_range_evaluation(X));
  Theorem bound = cf_use("finite-image-cardinality", fun_domain(X), body,
                         logic_and_right(given));
  Theorem cards =
      fol_object_congruence(logic_eq_symmetry(range),
                            unary(require_cardinality(state), context.Bvar0));
  return fol_eq_rewrite_bounded(
      bound,
      fol_object_congruence(
          cards,
          set_subset(context.Bvar0, ctx_lift(cardinality(fun_domain(X))))),
      NULL);
}

static void finite_function_dependencies(const char *name) {
  const char *deps[4] = {0};
  if (!strcmp(name, "function-cardinality")) {
    deps[0] = "function-domain-equipotent";
    deps[1] = "cardinality-invariant";
  }
  if (!strcmp(name, "finite-function"))
    deps[0] = "function-cardinality";
  if (!strcmp(name, "finite-function-image"))
    deps[0] = "finite-image";
  if (!strcmp(name, "finite-image-cardinality")) {
    deps[0] = "finite-subset-cardinality";
    deps[1] = "cardinality-invariant";
  }
  if (!strcmp(name, "finite-function-image-cardinality"))
    deps[0] = "finite-image-cardinality";
  for (unsigned i = 0; i < 4 && deps[i]; ++i)
    require_cardinal_theorem(state, cardinal_challenge(deps[i]));
}
typedef struct {
  Symbol a,x,y,predicate,smaller,body,original,image;
  Theorem xIn,yIn,different,value;
} FiniteImageCollision;

static Theorem collision_selected(const FiniteImageCollision *c,Symbol w,Theorem member,Theorem apart){
  return rewrite_back(bool_implications_conjoin(member,apart),select_equation(w,c->a,c->predicate));
}

static Theorem collision_image_put(const FiniteImageCollision *c,Symbol out,Symbol w,Theorem in,Theorem value){
  Symbol g=get_thm(in)->x;
  Theorem law=set_image_membership(out,c->smaller,c->body);
  Theorem change=cf_chain(value,cf_under(g,proof_symm(fol_value(w,c->body))));
  Theorem found=fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(in,change));
  return rewrite_back(found,law);
}

static Theorem collision_image_same(const FiniteImageCollision *c,Theorem smaller,Symbol g){
  Theorem law=logic_from_truth(g,proof_equation(set_image_monotone(c->smaller,c->a,c->body)));
  Theorem one=apply(law,smaller);
  Symbol out=set_subset_witness(c->original,c->image),h=and(g,set_in(out,c->original));
  Theorem seen=logic_rewrite(logic_and_right(logic_assume(h)),set_image_membership(out,c->a,c->body));
  Symbol w=fol_witness(get_thm(seen)->y,true),atom=eq_value(w,c->y),no=not(atom);
  Symbol present=and(h,atom),absent=and(h,no),options=term(boolean.Or,atom,no);
  Theorem choices=logic_from_truth(h,proof_symm(boolean_equation(options,boolean.True,1,&atom)));
  Theorem actual=fol_exists_eliminate(seen),wIn=logic_and_left(actual);
  Theorem value=cf_chain(logic_and_right(actual),cf_under(h,fol_value(w,c->body)));
  Theorem move=fol_object_congruence(logic_and_right(logic_assume(present)),c->body);
  Theorem old=cf_chain(logic_weaken(present,value),move);
  Theorem other=cf_chain(old,logic_eq_symmetry(logic_weaken(present,c->value)));
  Theorem xin=collision_selected(c,c->x,logic_weaken(present,c->xIn),logic_weaken(present,c->different));
  Theorem first=collision_image_put(c,out,c->x,xin,other);
  Theorem win=collision_selected(c,w,logic_weaken(absent,wIn),logic_and_right(logic_assume(absent)));
  Theorem second=collision_image_put(c,out,w,win,logic_weaken(absent,value));
  Theorem two=set_subset_intro(c->original,c->image,logic_curry(logic_or_cases(choices,first,second)));
  return logic_rewrite(bool_implications_conjoin(one,two),set_extensionality(c->image,c->original));
}

static Theorem collision_proper(const FiniteImageCollision *c,Symbol g){
  Symbol equal=eq_value(c->smaller,c->a),h=and(g,equal),y=c->y;
  Theorem moved=logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(logic_assume(h))),y,true);
  Theorem sub=logic_eq_rewrite(logic_weaken(h,c->yIn),moved);
  Theorem impossible=logic_and_right(select_member(sub,c->a,c->predicate,y));
  Symbol self=eq_value(y,y);
  Theorem wrong=logic_contradiction(logic_from_truth(h,proof_equation(eq_reflexive(y))),matched(impossible,not(self)),boolean.False);
  Theorem rule=boolean_equation(term(boolean.Impl,equal,boolean.False),not(equal),1,&equal);
  return logic_rewrite(logic_curry(wrong),rule);
}

static Theorem finite_equal_image_cancel(void){
  Symbol b=context.Bvar0,a=unary(boolean.P0,X),points=unary(boolean.P1,X);
  Symbol x=unary(boolean.P0,points),y=unary(boolean.P1,points),card=require_cardinality(state);
  Symbol ax=get_thm(fol_value(x,Y))->f,ay=get_thm(fol_value(y,Y))->f;
  Symbol letX=term(context.Let,x,Y),letY=term(context.Let,y,Y);
  Symbol original=set_image(a,Y),size=eq_value(unary(card,original),unary(card,a));
  Symbol g=and(cf_finite(a),and(size,and(set_in(x,a),and(set_in(y,a),eq_value(letX,letY)))));
  Symbol goal=eq_value(x,y),bad=not(goal),h=and(g,bad),predicate=not(eq_value(b,ctx_lift(y)));
  Symbol small=set_select(a,predicate),image=set_image(small,Y);
  Theorem input=logic_and_left(logic_assume(h)),sizes=logic_and_right(input),data=logic_and_right(sizes);
  Theorem tail=logic_and_right(data);
  FiniteImageCollision c={.a=a,.x=x,.y=y,.predicate=predicate,.smaller=small,.body=Y,.original=original,.image=image,
    .xIn=logic_and_left(data),.yIn=logic_and_left(tail),.different=logic_and_right(logic_assume(h)),
    .value=matched(logic_and_right(tail),eq_value(ax,ay))};
  Theorem subset=logic_from_truth(h,proof_equation(set_select_subset(a,predicate))),finite=logic_and_left(input);
  Theorem sb=cf_use("finite-subset",small,a,bool_implications_conjoin(finite,subset));
  Theorem strict=cf_use("finite-proper-subset-cardinality",small,a,
    bool_implications_conjoin(finite,bool_implications_conjoin(subset,collision_proper(&c,h))));
  Theorem equal=cf_chain(fol_object_congruence(collision_image_same(&c,subset,h),unary(card,b)),logic_and_left(sizes));
  Theorem bound=cf_use("finite-image-cardinality",small,Y,sb);
  Theorem inclusion=fol_eq_rewrite_bounded(bound,fol_object_congruence(equal,set_subset(b,ctx_lift(unary(card,small)))),NULL);
  Symbol own=set_in(unary(card,small),unary(card,small));
  Theorem rule=logic_from_truth(h,proof_equation(set_subset_eliminate(unary(card,small),unary(card,a),unary(card,small))));
  Theorem contradiction=apply(apply(rule,inclusion),strict);
  Theorem no=logic_from_truth(h,set_fact("membership-irreflexive",unary(card,small),Y,not(own)));
  Theorem wrong=logic_contradiction(contradiction,no,boolean.False);
  return logic_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,bad,boolean.False),goal,1,&goal));
}
