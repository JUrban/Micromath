#include "prover/core/library.h"
/* Shared source for the image and preimage fixed-point proofs. The two
 * translation units select which coordinate is tested and projected. This
 * is a C implementation template, not an extra logical rule: both versions
 * derive every theorem through the same ordinary kernel operations.
 * Requires CB_FIXED(name), CB_FIXED_LABEL, CB_IMAGE_SOURCE, CB_IMAGE_TARGET. */
static Symbol image_source(Symbol e) { return unary(CB_IMAGE_SOURCE,e); }
static Symbol image_target(Symbol e) { return unary(CB_IMAGE_TARGET,e); }

Symbol CB_FIXED(relation_image)(Symbol graph, Symbol set) {
  Symbol restricted = set_select(graph, set_in(image_source(context.Bvar0), ctx_lift(set)));
  return set_image(restricted, image_target(context.Bvar0));
}

Symbol CB_FIXED(transform)(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set) {
  return set_difference(a, CB_FIXED(relation_image)(backward, set_difference(b, CB_FIXED(relation_image)(forward, set))));
}

static Symbol cut_body(Symbol a, Symbol b, Symbol forward, Symbol backward) {
  /* Select x from A, but quantify over every prefixed set S. No set of
   * all candidates is formed; the surrounding selection bounds the cut. */
  Symbol s = context.Bvar0, x = ctx_bvar(1);
  Symbol prefixed = set_subset(CB_FIXED(transform)(lift2(a), lift2(b), lift2(forward), lift2(backward), s), s);
  return implies(prefixed, set_in(x, s));
}

static Symbol cut_predicate(Symbol a, Symbol b, Symbol forward, Symbol backward) {
  return quant_all(cut_body(a, b, forward, backward));
}

/* Keep one graph-edge witness throughout: change its tested-coordinate
 * membership, retaining both its graph membership and projected value. */
static Theorem CB_FIXED(relation_image_monotone_derive)(Symbol graph, Symbol first, Symbol second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol p=set_in(image_source(context.Bvar0),ctx_lift(first));
  Symbol q=set_in(image_source(context.Bvar0),ctx_lift(second));
  Symbol selected_a=set_select(graph,p), selected_b=set_select(graph,q);
  Symbol body=image_target(context.Bvar0);
  Symbol source=set_image(selected_a,body), target=set_image(selected_b,body);
  Symbol x=set_subset_witness(source,target), hypothesis=set_subset(first,second);
  Symbol guard=and(hypothesis,set_in(x,source));
  Theorem left=set_image_membership(x,selected_a,body);
  Theorem exists=logic_rewrite(logic_extract(guard,set_in(x,source)),left);
  Symbol e=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists), equality=logic_and_right(parts);
  Theorem selected=logic_rewrite(logic_and_left(parts),set_select_membership(e,graph,p));
  selected=logic_rewrite(selected,proof_congruence(boolean.And,proof_refl(set_in(e,graph)),fol_evaluate(e,p)));
  Theorem in_second=logic_apply(logic_weaken(guard,set_subset_eliminate(image_source(e),first,second)),
    logic_and_right(selected));
  Theorem target_edge=bool_implications_conjoin(logic_and_left(selected),logic_rewrite_reverse(in_second,fol_evaluate(e,q)));
  target_edge=logic_rewrite_reverse(target_edge,set_select_membership(e,graph,q));
  Theorem right=set_image_membership(x,selected_b,body);
  Theorem result=fol_exists_intro(get_thm(right)->f,e,bool_implications_conjoin(target_edge,equality));
  result=logic_rewrite_reverse(result,right);
  return theory_scratch_return(mark,set_subset_intro(source,target,logic_curry(result)));
}

static Theorem transform_monotone_derive(const Symbol *v) {
  Symbol a=v[0], b=v[1], forward=v[2], backward=v[3], first=v[4], second=v[5];
  ScratchMark mark = theory_scratch_mark();
  Symbol f_first = CB_FIXED(relation_image)(forward, first), f_second = CB_FIXED(relation_image)(forward, second);
  Symbol first_complement = set_difference(b, f_first), second_complement = set_difference(b, f_second);
  Theorem result = CB_FIXED(relation_image_monotone)(forward, first, second);
  result = bool_implication_transitive(result, set_difference_antitone(f_first, f_second, b));
  result = bool_implication_transitive(result, CB_FIXED(relation_image_monotone)(backward, second_complement, first_complement));
  result = bool_implication_transitive(result,
    set_difference_antitone(CB_FIXED(relation_image)(backward, second_complement), CB_FIXED(relation_image)(backward, first_complement), a));
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(CB_FIXED(transform_monotone), (Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol first, Symbol second), (a,b,forward,backward,first,second)) {
  static const ProofRecipe recipe={.name="schema " CB_FIXED_LABEL "transform monotone",.arity=6,
    .derive_many=transform_monotone_derive};
  Symbol args[]={a,b,forward,backward,first,second};
  return proof_recipe_apply_many(&recipe,args);
}

PROFILE_PROOF(CB_FIXED(transform_subset), (Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set), (a, b, forward, backward, set)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol value = CB_FIXED(transform)(a, b, forward, backward, set);
  ThmBody selected = *get_thm(theory_node(value).definition);
  theory_require(selected.f == prover_select() && selected.x == a, "Cantor--Bernstein map is a selection of A");
  return theory_scratch_return(mark, set_select_subset(a, selected.y));
}

PROFILE_PROOF(CB_FIXED(cut_subset), (Symbol a, Symbol b, Symbol forward, Symbol backward), (a, b, forward, backward)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, set_select_subset(a, cut_predicate(a, b, forward, backward)));
}

static Theorem difference_rewrite(Theorem a, Theorem b) {
  ScratchMark mark = theory_scratch_mark();
  Theorem lifted = proof_congruence(context.Lift, b, b);
  Theorem predicate = proof_congruence(sets.In, proof_refl(context.Bvar0), lifted);
  predicate = proof_congruence(boolean.Not, predicate, predicate);
  return theory_scratch_return(mark, proof_congruence(prover_select(), a, predicate));
}

static Theorem relation_image_rewrite(Theorem graph, Theorem set) {
  ScratchMark mark = theory_scratch_mark();
  Theorem predicate = proof_congruence(sets.In, proof_refl(image_source(context.Bvar0)),
    proof_congruence(context.Lift, set, set));
  Theorem restriction = proof_congruence(prover_select(), graph, predicate);
  return theory_scratch_return(mark, proof_congruence(sets.Image, restriction, proof_refl(image_target(context.Bvar0))));
}

static Theorem transform_rewrite(Theorem a, Theorem b, Theorem forward, Theorem backward, Theorem set) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = relation_image_rewrite(forward, set);
  result = difference_rewrite(b, result);
  result = relation_image_rewrite(backward, result);
  return theory_scratch_return(mark, difference_rewrite(a, result));
}

static Theorem relation_image_compose(Symbol graph, Symbol set, Symbol env, Symbol inverse, Theorem law) {
  ScratchMark mark = theory_scratch_mark();
  Symbol predicate = set_in(image_source(context.Bvar0), ctx_lift(set));
  Symbol restricted = set_select(graph, predicate);
  Symbol shifted = pair(context.Bvar0, ctx_lift(env));
  Theorem result = set_image_compose(restricted, image_target(context.Bvar0), env, inverse, law);
  Theorem restriction = set_select_compose(graph, predicate, env, inverse, law);
  Theorem rebased = ctx_congruence(sets.In, image_source(context.Bvar0), ctx_lift(set), shifted);
  rebased = proof_trans(rebased, proof_congruence(sets.In,
    ctx_normalize(image_source(context.Bvar0), shifted), quant_rebase_lift(set, env)));
  restriction = proof_trans(restriction, proof_congruence(prover_select(), proof_refl(ctx_comp(graph, env)), rebased));
  return theory_scratch_return(mark, proof_trans(result,
    proof_congruence(sets.Image, restriction, ctx_normalize(image_target(context.Bvar0), shifted))));
}

static Theorem transform_compose_derive(Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set,
                                       Symbol env, Symbol inverse, Theorem law) {
  ScratchMark mark = theory_scratch_mark();
  Symbol f_image = CB_FIXED(relation_image)(forward, set), complement = set_difference(b, f_image);
  Symbol g_image = CB_FIXED(relation_image)(backward, complement);
  Theorem f = relation_image_compose(forward, set, env, inverse, law);
  Theorem bc = set_difference_compose(b, f_image, env, inverse, law);
  bc = proof_trans(bc, difference_rewrite(proof_refl(ctx_comp(b, env)), f));
  Theorem g = relation_image_compose(backward, complement, env, inverse, law);
  g = proof_trans(g, relation_image_rewrite(proof_refl(ctx_comp(backward, env)), bc));
  Theorem result = set_difference_compose(a, g_image, env, inverse, law);
  return theory_scratch_return(mark,
    proof_trans(result, difference_rewrite(proof_refl(ctx_comp(a, env)), g)));
}

/* Binding environments have explicit left inverses. Derive those laws in
 * the shared theorem itself, without asserting a generic inverse premise. */
static Theorem transform_one_binding(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=ctx_extend(v[5]);
  Theorem law=ctx_normalize(context.Tail,env);
  return theory_scratch_return(mark,
    transform_compose_derive(v[0],v[1],v[2],v[3],v[4],env,context.Tail,law));
}
static Theorem transform_two_bindings(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=pair(v[5],ctx_extend(v[6])), inverse=ctx_comp(context.Tail,context.Tail);
  Theorem law=ctx_normalize(inverse,env);
  return theory_scratch_return(mark,
    transform_compose_derive(v[0],v[1],v[2],v[3],v[4],env,inverse,law));
}
static bool pair_body(Symbol s, Symbol *first, Symbol *second) {
  Theorem definition=theory_node(s).definition;
  if (!definition) return false;
  ThmBody h=*get_thm(definition);
  if (h.f!=boolean.Pair) return false;
  *first=h.x; *second=h.y;
  return true;
}
PROFILE_PROOF(CB_FIXED(transform_compose), (Symbol a, Symbol b, Symbol forward, Symbol backward, Symbol set,
                             Symbol env, Symbol inverse, Theorem law), (a, b, forward, backward, set, env, inverse, law)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(law);
  theory_require(h.out==ctx_comp(inverse,env) && h.f==context.Id && h.x==X && h.y==Y,
                 "transform context substitution needs a proved left inverse");
  Symbol value,tail,previous,end;
  if (pair_body(env,&value,&tail)) {
    if (tail==context.Id && inverse==context.Tail) {
      static const ProofRecipe recipe={.name="schema " CB_FIXED_LABEL "transform one binding",.arity=6,
        .equation=true,.derive_many=transform_one_binding};
      Symbol arguments[]={a,b,forward,backward,set,value};
      return theory_scratch_return(mark,proof_recipe_apply_many(&recipe,arguments));
    }
    if (pair_body(tail,&previous,&end) && end==context.Id && inverse==ctx_comp(context.Tail,context.Tail)) {
      static const ProofRecipe recipe={.name="schema " CB_FIXED_LABEL "transform two bindings",.arity=7,
        .equation=true,.derive_many=transform_two_bindings};
      Symbol arguments[]={a,b,forward,backward,set,value,previous};
      return theory_scratch_return(mark,proof_recipe_apply_many(&recipe,arguments));
    }
  }
  return theory_scratch_return(mark,transform_compose_derive(a,b,forward,backward,set,env,inverse,law));
}

/* Keep the universal quantifier visible when assigning the outer element.
 * It is transported using the proved inverse Tail * extend(x) = Id. */
static Theorem cut_membership_derive(Symbol x, Symbol a, Symbol b, Symbol f, Symbol g) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = cut_body(a, b, f, g), predicate = quant_all(body), env = ctx_extend(x);
  Theorem evaluation = proof_expand(context.Let, x, predicate);
  evaluation = proof_trans(evaluation,
    quant_all_compose(body, env, context.Tail, ctx_normalize(context.Tail, env)));
  Theorem result = set_select_membership(x, a, predicate);
  return theory_scratch_return(mark, proof_trans(result,
    proof_congruence(boolean.And, proof_refl(set_in(x, a)), logic_round_result(evaluation))));
}

static Theorem cut_membership_recipe(const Symbol *v) {
  return cut_membership_derive(v[0],v[1],v[2],v[3],v[4]);
}
static Theorem cut_membership(Symbol x, Symbol a, Symbol b, Symbol f, Symbol g) {
  static const ProofRecipe recipe={.name="schema " CB_FIXED_LABEL "cut membership",.arity=5,
    .equation=true,.derive_many=cut_membership_recipe};
  Symbol v[]={x,a,b,f,g};
  return proof_recipe_apply_many(&recipe,v);
}

/* Evaluate both bound variables at once. This avoids assuming a context
 * law for a nested quantified expression or surjectivity of pair. */
static Theorem cut_at_derive(Symbol x, Symbol s, Symbol a, Symbol b, Symbol f, Symbol g) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = cut_body(a, b, f, g), env = pair(s, ctx_extend(x));
  Symbol inverse = ctx_comp(context.Tail, context.Tail);
  Theorem law = ctx_normalize(inverse, env);
  Symbol transform = CB_FIXED(transform)(lift2(a), lift2(b), lift2(f), lift2(g), context.Bvar0);
  Symbol prefixed = set_subset(transform, context.Bvar0);
  Symbol member = set_in(ctx_bvar(1), context.Bvar0);
  Theorem map = CB_FIXED(transform_compose)(lift2(a), lift2(b), lift2(f), lift2(g), context.Bvar0, env, inverse, law);
  map = proof_trans(map, transform_rewrite(ctx_normalize(lift2(a), env), ctx_normalize(lift2(b), env),
    ctx_normalize(lift2(f), env), ctx_normalize(lift2(g), env), ctx_normalize(context.Bvar0, env)));
  Theorem pre = set_subset_compose(transform, context.Bvar0, env, inverse, law);
  pre = proof_trans(pre, proof_congruence(sets.Subset, map, ctx_normalize(context.Bvar0, env)));
  Theorem inner = ctx_congruence(boolean.Impl, prefixed, member, env);
  inner = proof_trans(inner, proof_congruence(boolean.Impl, pre, ctx_normalize(member, env)));
  Theorem evaluated = proof_trans(quant_rebase_at(s, body, ctx_extend(x)), inner);
  return theory_scratch_return(mark, logic_round_result(evaluated));
}

static Theorem cut_at_recipe(const Symbol *v) {
  return cut_at_derive(v[0],v[1],v[2],v[3],v[4],v[5]);
}
static Theorem cut_at(Symbol x, Symbol s, Symbol a, Symbol b, Symbol f, Symbol g) {
  static const ProofRecipe recipe={.name="schema " CB_FIXED_LABEL "cut evaluation",.arity=6,
    .equation=true,.derive_many=cut_at_recipe};
  Symbol v[]={x,s,a,b,f,g};
  return proof_recipe_apply_many(&recipe,v);
}

PROFILE_PROOF(CB_FIXED(cut_lower), (Symbol a, Symbol b, Symbol f, Symbol g, Symbol s), (a, b, f, g, s)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol cut = set_select(a, cut_predicate(a, b, f, g));
  Symbol guard = set_subset(CB_FIXED(transform)(a, b, f, g, s), s);
  Symbol x = set_subset_witness(cut, s), member = set_in(x, cut);
  Theorem hypotheses = bool_and_projection(guard, member, false);
  Theorem pieces = logic_rewrite(bool_and_projection(guard, member, true), cut_membership(x, a, b, f, g));
  Symbol body = quant_rebase(cut_body(a, b, f, g), ctx_extend(x));
  Theorem all = bool_implication_transitive(logic_and_right(pieces), quant_all_eliminate(s, body));
  all = logic_rewrite(all, cut_at(x, s, a, b, f, g));
  Theorem result = logic_apply(all, hypotheses);
  return theory_scratch_return(mark, set_subset_intro(cut, s, logic_curry(result)));
}

PROFILE_PROOF(CB_FIXED(cut_prefixed), (Symbol a, Symbol b, Symbol f, Symbol g), (a, b, f, g)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol cut = set_select(a, cut_predicate(a, b, f, g));
  Symbol tc = CB_FIXED(transform)(a, b, f, g, cut), x = set_subset_witness(tc, cut);
  Symbol body = quant_rebase(cut_body(a, b, f, g), ctx_extend(x));
  Symbol s = quant_choice(unary(boolean.Not, body));
  Symbol ts = CB_FIXED(transform)(a, b, f, g, s);
  Symbol p = set_in(x, tc), pre = set_subset(ts, s);
  Symbol guard = and(p, pre);
  /* For an arbitrary prefixed S, C <= S gives
   * T(C) <= T(S) <= S. Instantiate this at the cut's actual universal
   * counterexample S and the subset counterexample x; no generalization
   * rule or asserted local hypothesis is needed. */
  Theorem assumed = logic_assume(guard);
  Theorem lower = bool_implication_transitive(logic_and_right(assumed), CB_FIXED(cut_lower)(a, b, f, g, s));
  Theorem map = bool_implication_transitive(lower, CB_FIXED(transform_monotone)(a, b, f, g, cut, s));
  /* Use both inclusions at x directly: do not close tc <= s only to
   * eliminate it immediately at this same element. */
  Theorem member = logic_apply(bool_implication_transitive(map,set_subset_eliminate(x,tc,ts)),
    logic_and_left(assumed));
  member = logic_apply(bool_implication_transitive(logic_and_right(assumed),set_subset_eliminate(x,ts,s)),member);
  Theorem universal = logic_curry(member);
  universal = logic_rewrite_reverse(universal,cut_at(x, s, a, b, f, g));
  universal = logic_rewrite_reverse(universal,quant_all_counterexample(body));

  Theorem in_a = bool_apply_implication(set_subset_eliminate(x, tc, a), CB_FIXED(transform_subset)(a, b, f, g, cut));
  in_a = proof_as_application(in_a, boolean.Impl, p, set_in(x, a));
  Theorem result = bool_implications_conjoin(in_a, universal);
  result = logic_rewrite_reverse(result,cut_membership(x, a, b, f, g));
  result = set_subset_intro(tc, cut, logic_from_truth(boolean.True, proof_equation(result)));
  return theory_scratch_return(mark, logic_close(result));
}

PROFILE_PROOF(CB_FIXED(fixed_point), (Symbol a, Symbol b, Symbol f, Symbol g), (a, b, f, g)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol cut = set_select(a, cut_predicate(a, b, f, g)), tc = CB_FIXED(transform)(a, b, f, g, cut);
  Theorem prefixed = CB_FIXED(cut_prefixed)(a, b, f, g);
  /* T(C) <= C implies T(T(C)) <= T(C). Leastness at this prefixed
   * set T(C) gives C <= T(C); extensionality closes the equality. */
  Theorem mapped = bool_apply_implication(CB_FIXED(transform_monotone)(a, b, f, g, tc, cut), prefixed);
  Theorem reverse = bool_apply_implication(CB_FIXED(cut_lower)(a, b, f, g, tc), mapped);
  Theorem both = logic_close(bool_implications_conjoin(logic_from_truth(boolean.True, prefixed),
                                              logic_from_truth(boolean.True, reverse)));
  return theory_scratch_return(mark, proof_trans(both, set_extensionality(tc, cut)));
}

static Theorem CB_FIXED(relation_image_monotone_recipe)(const Symbol *v) {
  return CB_FIXED(relation_image_monotone_derive)(v[0],v[1],v[2]);
}
PROFILE_PROOF(CB_FIXED(relation_image_monotone), (Symbol graph, Symbol first, Symbol second), (graph, first, second)) {
  static const ProofRecipe recipe={.name="schema " CB_FIXED_LABEL "relation_image_monotone",.arity=3,
    .equation=false,.derive_many=CB_FIXED(relation_image_monotone_recipe)};
  Symbol arguments[]={graph, first, second};
  return proof_recipe_apply_many(&recipe,arguments);
}
