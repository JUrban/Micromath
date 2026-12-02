#include "prover/topology/internal.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/walkup.h"
#include "definitions/lists.h"
#include "prover/four-color/theorems.h"

typedef struct {
  Symbol carrier, old, a, b;
  Theorem oldDomain, oldImage, oldInjective, aIn, bIn, apart;
} Splice;

typedef struct { Theorem typed, involution, value; } SwitchAt;

static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair,a,b); }
static Symbol both(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol neg(Symbol p) { return unary(boolean.Not,p); }
static Symbol fst(Symbol p) { return unary(boolean.P0,p); }
static Symbol snd(Symbol p) { return unary(boolean.P1,p); }
static Symbol at(Symbol p, Symbol x) { return term(require_graph_apply(topology_state),p,x); }
static Theorem conjoin(Theorem p, Theorem q) { return bool_implications_conjoin(p,q); }
static Theorem rewrite(Theorem t, Theorem eq) { return fol_eq_rewrite_bounded(t,eq,NULL); }
static Symbol switch_at(Symbol a, Symbol b, Symbol x) {
  return ite(eq_value(x,a),b,ite(eq_value(x,b),a,x));
}
static Theorem choose_ite(Symbol tested, Symbol a, Symbol b, bool first, Theorem premise) {
  return bool_implication_transitive(premise,topology_paste_selection(tested,a,b,first));
}
static Theorem reflexive(Symbol g, Symbol x) { return topology_exact_under(g,proof_refl(x)); }
static Theorem swap_at_a(const Splice *v, Symbol g) {
  Symbol a = v->a, b = v->b;
  return choose_ite(eq_value(a,a),b,ite(eq_value(a,b),a,a),true,reflexive(g,a));
}
static Theorem swap_at_b(const Splice *v, Symbol g) {
  Symbol a = v->a, b = v->b;
  Theorem diff = fol_rewrite(logic_weaken(g,v->apart),proof_diagonal_congruence(boolean.Not,eq_symmetric_values(a,b)));
  Theorem left = choose_ite(eq_value(b,a),b,ite(eq_value(b,b),a,b),false,diff);
  Theorem right = choose_ite(eq_value(b,b),a,b,true,reflexive(g,b));
  return topology_equal_chain(left,right);
}
static Theorem double_switch(const Splice *v, Theorem xy, Theorem yx) {
  Symbol body = switch_at(ctx_lift(v->a),ctx_lift(v->b),context.Bvar0);
  return topology_equal_chain(fol_object_congruence(xy,body),yx);
}
static SwitchAt switch_branch(const Splice *v, Symbol x, unsigned branch, Theorem member,
                              Theorem first, Theorem second) {
  Symbol g = get_thm(member)->x, a = v->a, b = v->b, p = v->old;
  Symbol test1 = eq_value(x,a), test2 = eq_value(x,b);
  Theorem index = choose_ite(test1,b,ite(test2,a,x),branch == 0,first);
  Theorem lookup = choose_ite(test1,at(p,b),ite(test2,at(p,a),at(p,x)),branch == 0,first);
  if (branch) {
    index = topology_equal_chain(index,choose_ite(test2,a,x,branch == 1,second));
    lookup = topology_equal_chain(lookup,choose_ite(test2,at(p,a),at(p,x),branch == 1,second));
  }
  Theorem live = branch == 0 ? logic_weaken(g,v->bIn) : branch == 1 ? logic_weaken(g,v->aIn) : member;
  live = rewrite(live,topology_guarded_argument(sets.In,logic_eq_symmetry(index),v->carrier,false));
  Theorem again = branch == 0 ? swap_at_b(v,g) : branch == 1 ? swap_at_a(v,g) : index;
  if (branch < 2)
    again = topology_equal_chain(again,logic_eq_symmetry(branch == 0 ? first : second));
  Theorem value = topology_equal_chain(topology_guarded_argument(require_graph_apply(topology_state),index,p,true),
                                       logic_eq_symmetry(lookup));
  Theorem twice = double_switch(v,index,again);
  return (SwitchAt){live,twice,value};
}
static SwitchAt switch_details(const Splice *v, Symbol x, Theorem member) {
  Symbol g = get_thm(member)->x, ca = eq_value(x,v->a), cb = eq_value(x,v->b);
  Symbol yes = both(g,ca), later = both(g,neg(ca));
  Symbol middle = both(later,cb), last = both(later,neg(cb));
  SwitchAt first = switch_branch(v,x,0,logic_weaken(yes,member),logic_and_right(logic_assume(yes)),0);
  SwitchAt second = switch_branch(v,x,1,logic_weaken(middle,member),logic_extract(middle,neg(ca)),logic_and_right(logic_assume(middle)));
  SwitchAt third = switch_branch(v,x,2,logic_weaken(last,member),logic_extract(last,neg(ca)),logic_and_right(logic_assume(last)));
  Theorem c0 = logic_from_truth(g,proof_symm(bool_or_complement(ca)));
  Theorem c1 = logic_from_truth(later,proof_symm(bool_or_complement(cb)));
  return (SwitchAt){logic_or_cases(c0,first.typed,logic_or_cases(c1,second.typed,third.typed)),
                    logic_or_cases(c0,first.involution,logic_or_cases(c1,second.involution,third.involution)),
                    logic_or_cases(c0,first.value,logic_or_cases(c1,second.value,third.value))};
}
static Theorem image_index(Symbol index, Symbol value, Symbol carrier, Symbol body, Theorem member, Theorem equation) {
  Theorem definition = set_image_membership(value,carrier,body);
  Theorem ex = fol_exists_intro(get_thm(definition)->f,index,conjoin(member,equation));
  return fol_rewrite_reverse(ex,definition);
}

static Theorem switched_image(const Splice *v, Symbol body, Symbol oldBody, Symbol g) {
  Symbol d = v->carrier, p = v->old, set[2] = {set_image(d,body),set_image(d,oldBody)};
  Theorem sub[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol source = set[i], target = set[1-i], y = set_subset_witness(source,target), h = both(g,set_in(y,source));
    Theorem unpack = fol_rewrite(logic_and_right(logic_assume(h)),set_image_membership(y,d,i ? oldBody : body));
    Symbol x = fol_witness(get_thm(unpack)->y,true), sw = switch_at(v->a,v->b,x);
    Theorem data = fol_exists_eliminate(unpack), member = topology_matched(logic_and_left(data),set_in(x,d));
    SwitchAt sourceIndex = switch_details(v,x,member);
    Theorem value = logic_and_right(data);
    if (i) {
      value = topology_equal_chain(value,logic_eq_symmetry(topology_guarded_argument(
          require_graph_apply(topology_state),sourceIndex.involution,p,true)));
      value = topology_matched(value,eq_value(y,at(p,switch_at(v->a,v->b,sw))));
    }
    Theorem inTarget = image_index(sw,y,d,i ? body : oldBody,sourceIndex.typed,value);
    sub[i] = set_subset_intro(source,target,logic_curry(inTarget));
  }
  return fol_rewrite(conjoin(sub[0],sub[1]),set_extensionality(set[0],set[1]));
}
static Theorem from_old_perm(const Splice *v, Symbol x, Symbol y, Theorem inX, Theorem inY, Theorem eq) {
  Symbol g = get_thm(eq)->x, p = v->old;
  Theorem domain = logic_eq_symmetry(logic_weaken(g,v->oldDomain));
  inX = rewrite(inX,topology_guarded_argument(sets.In,domain,x,true));
  inY = rewrite(inY,topology_guarded_argument(sets.In,domain,y,true));
  Theorem facts = conjoin(logic_weaken(g,v->oldInjective),conjoin(conjoin(inX,inY),eq));
  Symbol raw[] = {require_function(topology_state),require_injective_function(topology_state),
                  require_function_domain(topology_state),require_graph_apply(topology_state)};
  FolFold scopes[4];
  for (unsigned i = 0; i < 4; ++i)
    fol_unfold_begin(scopes+i,raw[i]);
  Theorem rule = proof_equation(fun_injective_values(p,x,y));
  Symbol premise = topology_application(get_thm(rule)->f,boolean.Impl).x;
  Theorem result = logic_apply(logic_from_truth(g,rule),topology_matched(facts,premise));
  for (unsigned i = 4; i > 0; --i)
    fol_fold_end(scopes+i-1);
  return topology_matched(result,eq_value(x,y));
}

static Theorem switched_injective(const Splice *v, Symbol body, Symbol g) {
  Symbol d = v->carrier, p = v->old;
  Symbol all = fun_graph_injectivity_predicate(d,body), points = fol_witness(all,false), x = fst(points), y = snd(points);
  ThmBody stage = topology_application(get_thm(fol_evaluate(points,fol_body(all,false)))->f,boolean.Impl);
  ThmBody equal = topology_application(stage.y,boolean.Impl);
  Symbol h = both(g,stage.x), k = both(h,equal.x);
  Theorem live = topology_matched(logic_extract(k,stage.x),both(set_in(x,d),set_in(y,d)));
  SwitchAt xx = switch_details(v,x,logic_and_left(live)), yy = switch_details(v,y,logic_and_right(live));
  Symbol x1 = switch_at(v->a,v->b,x), y1 = switch_at(v->a,v->b,y);
  Theorem data = topology_matched(logic_and_right(logic_assume(k)),eq_value(at(p,x1),at(p,y1)));
  Theorem index = from_old_perm(v,x1,y1,xx.typed,yy.typed,data);
  Symbol apply = switch_at(ctx_lift(v->a),ctx_lift(v->b),context.Bvar0);
  Theorem mapped = fol_object_congruence(index,apply);
  Theorem twice = topology_equal_chain(logic_eq_symmetry(xx.involution),topology_equal_chain(mapped,yy.involution));
  Theorem injectivity = fol_all_intro(all,logic_curry(logic_curry(topology_matched(twice,equal.y))));
  return bool_implication_transitive(injectivity,fun_graph_injective(topology_state,d,body));
}

static Theorem permutation_swap_exists(void) {
  FolFold uniform[12];
  topology_uniform_scopes(uniform);
  FolOperator operators[] = {{require_permutation_on(topology_state),0,2},
    {require_permutation_successor_swap(topology_state),0,2},{require_graph_apply(topology_state),0,2},
    {require_function_graph(topology_state),2,2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds,sizeof operators / sizeof *operators,operators);
  Symbol challenge = definition_require(topology_state,&jordan_challenge("permutation-swap-exists")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge,X,Y))->f,boolean.Impl);
  Symbol g = law.x, d = fst(X), p = snd(X), a = fst(Y), b = snd(Y), perm = require_permutation_on(topology_state);
  Theorem given = logic_assume(g), details = fol_rewrite(logic_and_left(given),topology_opened(perm,d,p));
  Theorem tail = logic_and_right(given);
  Splice v = {d,p,a,b,logic_and_left(logic_and_right(details)),logic_and_right(logic_and_right(details)),logic_and_left(details),
      topology_matched(logic_and_left(tail),set_in(a,d)),topology_matched(logic_and_left(logic_and_right(tail)),set_in(b,d)),
      topology_matched(logic_and_right(logic_and_right(tail)),neg(eq_value(a,b)))};
  Symbol key = context.Bvar0, oldBody = at(ctx_lift(p),key);
  Symbol body = at(ctx_lift(p),switch_at(ctx_lift(a),ctx_lift(b),key));
  Symbol graph = term(require_function_graph(topology_state),d,body);
  Theorem inj = switched_injective(&v,body,g);
  Theorem domain = logic_from_truth(g,proof_equation(fun_graph_domain(topology_state,d,body)));
  Theorem range = topology_exact_under(g,topology_exact_truth(fun_graph_range(topology_state,d,body)));
  Theorem index = switched_image(&v,body,oldBody,g);
  Theorem oldIsFunction = logic_and_left(fol_rewrite(v.oldInjective,topology_opened(require_injective_function(topology_state),p,p)));
  Theorem rangeLaw = fun_range_evaluation(p);
  Symbol rangePremise = get_thm(rangeLaw)->x;
  FolFold unroll;
  fol_unfold_begin(&unroll,require_function(topology_state));
  Theorem pRange = bool_implication_transitive(topology_matched(oldIsFunction,rangePremise),rangeLaw);
  fol_fold_end(&unroll);
  Theorem oldIndex = topology_opened(require_function_domain(topology_state),p,p);
  Theorem oldValue = topology_opened(require_graph_apply(topology_state),ctx_lift(p),context.Bvar0);
  Theorem canonical = proof_congruence(sets.Image,oldIndex,oldValue);
  pRange = topology_equal_chain(pRange,topology_exact_under(g,proof_symm(canonical)));
  Symbol rebased = ctx_comp(oldBody,ctx_keep(context.Tail));
  Theorem end = fol_object_congruence(v.oldDomain,set_image(context.Bvar0,rebased));
  pRange = topology_equal_chain(pRange,end);
  Theorem imageEq = topology_equal_chain(topology_equal_chain(range,index),topology_equal_chain(logic_eq_symmetry(pRange),v.oldImage));
  Theorem changed = fol_rewrite_reverse(conjoin(inj,conjoin(domain,imageEq)),topology_opened(perm,d,graph));
  Symbol swap = require_permutation_successor_swap(topology_state), data = pair(d,pair(p,graph));
  Theorem rule = topology_opened(swap,data,Y);
  Symbol all = get_thm(rule)->f, q = fol_witness(all,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(q,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem member = topology_matched(logic_and_right(logic_assume(h)),set_in(q,d));
  Theorem eq = topology_finite_label_value(d,body,q,member);
  eq = topology_equal_chain(eq,switch_details(&v,q,member).value);
  Theorem every = fol_all_intro(all,logic_curry(topology_matched(eq,row.y)));
  Theorem swapped = fol_rewrite_reverse(every,rule);
  Theorem result = fol_exists_intro(law.y,graph,conjoin(changed,swapped));
  fol_operators_end(folds,sizeof operators / sizeof *operators);
  topology_uniform_end(uniform);
  return result;
}

#include "corner-exchange.inc"
#include "disjoint-map-union.inc"
#include "single-edge-map.inc"
#include "two-corner-splice.inc"
#include "union-orbits.inc"
#include "four-cut-stitch.inc"
#include "cut-segments.inc"
#include "stitch-orbits.inc"
#include "swap-block.inc"
#include "tail-fiber-swaps.inc"

TopologyDerivation topology_ear_splice_derivation(const char *name) {
  if (!strcmp(name,"permutation-swap-exists"))
    return permutation_swap_exists;
  if (!strcmp(name,"face-corner-exchange"))
    return face_corner_exchange;
  if (!strcmp(name,"disjoint-finite-map-union"))
    return disjoint_finite_map_union;
  if (!strcmp(name,"single-drawn-edge-map"))
    return single_drawn_edge_map;
  if (!strcmp(name,"two-corner-face-splice"))
    return two_corner_face_splice;
  if (!strcmp(name,"disjoint-permutation-union-orbits"))
    return disjoint_permutation_union_orbits;
  if (!strcmp(name,"four-cut-stitch-permutations"))
    return four_cut_stitch_permutations;
  if (!strcmp(name,"permutation-cut-segments"))
    return permutation_cut_segments;
  if (!strcmp(name,"four-cut-stitch-orbits"))
    return four_cut_stitch_orbits;
  if (!strcmp(name,"successor-swap-values"))
    return successor_swap_values;
  if (!strcmp(name,"successor-swap-block-agreement"))
    return successor_swap_block_agreement;
  if (!strcmp(name,"two-tail-fiber-swaps"))
    return two_tail_fiber_swaps;
  if (!strcmp(name,"single-tail-fiber-swap"))
    return single_tail_fiber_swap;
  return NULL;
}
