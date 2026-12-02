#include "definitions/graphs.h"
#include "prover/four-color/internal.h"
#include "prover/lists/theorems.h"
#include "prover/topology/internal.h"

static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair,a,b); }
static Symbol fst(Symbol a) { return unary(boolean.P0,a); }
static Symbol snd(Symbol a) { return unary(boolean.P1,a); }
static Symbol neg(Symbol a) { return unary(boolean.Not,a); }
static Symbol value(Symbol f, Symbol i) { return term(require_graph_apply(topology_state),f,i); }
static Theorem together(Theorem a, Theorem b) { return bool_implications_conjoin(a,b); }
static Theorem change(Theorem fact, Theorem equality) {
  return fol_eq_rewrite_bounded(fact,equality,NULL);
}

static Theorem follow(Theorem rule, Theorem fact) {
  ThmBody implication = topology_application(get_thm(rule)->y,boolean.Impl);
  return logic_apply(rule,topology_matched(fact,implication.x));
}

static Theorem every_at(Theorem all, Symbol point, Theorem fact) {
  return follow(fol_all_eliminate(logic_weaken(get_thm(fact)->x,all),point),fact);
}

static Theorem apply_law(Theorem rule, Theorem fact) {
  rule = proof_equation(rule);
  ThmBody implication = topology_application(get_thm(rule)->f,boolean.Impl);
  return bool_implication_transitive(topology_matched(fact,implication.x),
      proof_as_application(rule,boolean.Impl,implication.x,implication.y));
}

static ThmBody goal(const char *name) {
  Symbol law = definition_require(topology_state,&jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(law,X,Y))->f,boolean.Impl);
}

static Symbol component(Symbol graph, Symbol root) {
  return term(require_graph_vertex_component(topology_state),graph,root);
}

static Theorem selected_member(Symbol x, Theorem selected) {
  Symbol op = require_select(topology_state);
  ThmBody view = topology_application(get_thm(selected)->f,op);
  Theorem unfolded = proof_congruence(sets.In,proof_refl(x),selected);
  Theorem select = set_select_membership(x,view.x,view.y);
  Theorem evaluation = proof_congruence(boolean.And,proof_refl(set_in(x,view.x)),fol_evaluate(x,view.y));
  return topology_chain(unfolded,topology_chain(select,evaluation));
}

static Theorem component_member(Symbol graph, Symbol root, Symbol x) {
  return selected_member(x,topology_opened(require_graph_vertex_component(topology_state),graph,root));
}

static Theorem graph_edge_vertices(void) {
  DefinitionState *s = topology_state;
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2}};
  FolFold scopes[2];
  fol_operators_begin(scopes,2,operators);
  ThmBody state = goal("graph-edge-vertices");
  Symbol g = state.x, a = fst(Y), b = snd(Y), e = set_upair(a,b), v = fst(X);
  Theorem h = logic_assume(g);
  Theorem typed = fol_rewrite(logic_and_left(h),topology_opened(require_simple_graph(s),X,X));
  Theorem edge = every_at(typed,e,logic_and_right(h));
  Theorem witnesses = fol_rewrite(edge,topology_opened(require_graph_edge_on(s),e,v));
  Symbol w = fol_witness(get_thm(witnesses)->y,true), u = fst(w), z = snd(w);
  Theorem data = fol_exists_eliminate(witnesses), membership = logic_and_left(data);
  Theorem subset = apply_law(set_upair_subset(u,z,v),membership);
  Theorem alias = logic_and_right(logic_and_right(data));
  subset = change(subset,topology_guarded_argument(sets.Subset,logic_eq_symmetry(alias),v,false));
  Theorem aEdge = fol_rewrite_reverse(logic_or_intro(topology_exact_under(g,proof_refl(a)),eq_value(a,b),false),
      set_upair_membership(a,a,b));
  Theorem bEdge = fol_rewrite_reverse(logic_or_intro(topology_exact_under(g,proof_refl(b)),eq_value(b,a),true),
      set_upair_membership(b,a,b));
  Theorem first = topology_subset_member(a,e,v,subset,aEdge);
  Theorem second = topology_subset_member(b,e,v,subset,bEdge);
  Theorem result = topology_matched(together(first,second),state.y);
  fol_operators_end(scopes,2);
  return result;
}

static Theorem graph_active_edge_subgraph(void) {
  DefinitionState *s = topology_state;
  FolOperator operators[] = {{require_simple_graph(s),0,1},{require_graph_edge_on(s),0,2}};
  FolFold scopes[2];
  fol_operators_begin(scopes,2,operators);
  ThmBody state = goal("graph-active-edge-subgraph");
  Symbol g = state.x, support = set_bigunion(Y), vertices = fst(X), edges = snd(X), subgraph = pair(support,Y);
  Symbol simple = require_simple_graph(s), on = require_graph_edge_on(s);
  Theorem given = logic_assume(g), smaller = logic_and_right(given);
  Theorem every = fol_rewrite(logic_and_left(given),topology_opened(simple,X,X));
  Theorem target = topology_opened(simple,subgraph,subgraph);
  Symbol all = get_thm(target)->f, edge = fol_witness(all,false), h = both(g,set_in(edge,Y));
  Theorem edgeIn = logic_and_right(logic_assume(h));
  Theorem orig = topology_subset_member(edge,Y,edges,logic_weaken(h,smaller),edgeIn);
  Theorem old = fol_rewrite(every_at(every,edge,orig),topology_opened(on,edge,vertices));
  Symbol w = fol_witness(get_thm(old)->y,true), u = fst(w), v = snd(w);
  Theorem props = logic_and_right(fol_exists_eliminate(old)), eq = logic_and_right(props);
  Symbol end[] = {u,v};
  Theorem points[2];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol t = end[j], opposite = end[1-j];
    Theorem ordered = logic_or_intro(topology_exact_under(h,proof_refl(t)),eq_value(t,opposite),j != 0);
    Theorem inside = fol_rewrite_reverse(ordered,set_upair_membership(t,u,v));
    inside = change(inside,topology_guarded_argument(sets.In,logic_eq_symmetry(eq),t,true));
    Theorem member = set_bigunion_membership(t,Y);
    Theorem exists = fol_exists_intro(get_thm(member)->f,edge,together(edgeIn,inside));
    points[j] = fol_rewrite_reverse(exists,member);
  }
  Theorem witness = topology_opened(on,edge,support);
  Theorem fields = together(together(points[0],points[1]),props);
  Theorem rebuilt = fol_exists_intro(get_thm(witness)->f,w,fields);
  Theorem newEdge = fol_rewrite_reverse(rebuilt,witness);
  Theorem restricted = fol_rewrite_reverse(fol_all_intro(all,logic_curry(newEdge)),target);

  Symbol x = set_subset_witness(support,vertices), k = both(g,set_in(x,support));
  Theorem inUnion = fol_rewrite(logic_and_right(logic_assume(k)),set_bigunion_membership(x,Y));
  edge = fol_witness(get_thm(inUnion)->y,true);
  Theorem source = fol_exists_eliminate(inUnion);
  orig = topology_subset_member(edge,Y,edges,logic_weaken(k,smaller),logic_and_left(source));
  Theorem fieldsOf = fol_rewrite(every_at(every,edge,orig),topology_opened(on,edge,vertices));
  w = fol_witness(get_thm(fieldsOf)->y,true);
  u = fst(w);
  v = snd(w);
  Theorem oldFields = fol_exists_eliminate(fieldsOf);
  Theorem included = apply_law(set_upair_subset(u,v,vertices),logic_and_left(oldFields));
  Theorem oldEdge = logic_and_right(logic_and_right(oldFields));
  Theorem overPair = change(logic_and_right(source),topology_guarded_argument(sets.In,oldEdge,x,true));
  Theorem point = topology_subset_member(x,set_upair(u,v),vertices,included,overPair);
  Theorem subset = set_subset_intro(support,vertices,logic_curry(point));
  Theorem result = topology_matched(together(restricted,subset),state.y);
  fol_operators_end(scopes,2);
  return result;
}

typedef struct {
  FolFold folds[5];
} ComponentScopes;

static void component_scopes(ComponentScopes *scopes) {
  DefinitionState *s = topology_state;
  FolOperator operators[] = {{require_graph_closed_vertices(s),0,2},{require_graph_vertex_component(s),0,2},
    {require_simple_graph(s),0,1},{require_graph_connected(s),0,1},{require_graph_induced_edges(s),0,2}};
  fol_operators_begin(scopes->folds,sizeof operators/sizeof *operators,operators);
}

static void component_end(ComponentScopes *scopes) {
  fol_operators_end(scopes->folds,sizeof scopes->folds/sizeof *scopes->folds);
}

static Theorem graph_component_self(void) {
  ComponentScopes scopes;
  component_scopes(&scopes);
  ThmBody state = goal("graph-component-self");
  Theorem definition = component_member(X,Y,Y);
  Symbol all = topology_application(get_thm(definition)->f,boolean.And).y;
  Symbol w = fol_witness(all,false), g = state.x;
  ThmBody row = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,row.x);
  Theorem inside = logic_and_right(logic_and_left(logic_and_right(logic_assume(h))));
  Theorem every = fol_all_intro(all,logic_curry(topology_matched(inside,row.y)));
  Theorem result = topology_matched(fol_rewrite_reverse(together(logic_assume(g),every),definition),state.y);
  component_end(&scopes);
  return result;
}

static Theorem graph_component_least(void) {
  ComponentScopes scopes;
  component_scopes(&scopes);
  ThmBody state = goal("graph-component-least");
  Symbol g = state.x, root = fst(Y), set = snd(Y), c = component(X,root);
  Symbol z = set_subset_witness(c,set), h = both(g,set_in(z,c));
  Theorem point = logic_and_right(logic_assume(h));
  Theorem fields = fol_rewrite(point,component_member(X,root,z));
  Theorem member = every_at(logic_and_right(fields),set,logic_extract(h,g));
  Theorem result = topology_matched(set_subset_intro(c,set,logic_curry(member)),state.y);
  component_end(&scopes);
  return result;
}

static Theorem component_subset(Symbol graph, Symbol root, Symbol guard) {
  Symbol source = component(graph,root), target = fst(graph), x = set_subset_witness(source,target);
  Symbol h = both(guard,set_in(x,source));
  Theorem info = fol_rewrite(logic_and_right(logic_assume(h)),component_member(graph,root,x));
  Theorem typed = topology_matched(logic_and_left(info),set_in(x,target));
  return set_subset_intro(source,target,logic_curry(typed));
}

static Theorem closed_step(Symbol edges, Symbol set, Symbol args, Theorem closure, Theorem incidence) {
  Theorem open = fol_rewrite(closure,topology_opened(require_graph_closed_vertices(topology_state),edges,set));
  return every_at(open,args,incidence);
}

static Theorem graph_component_closed(void) {
  DefinitionState *s = topology_state;
  require_topology_theorem(s,jordan_challenge("graph-edge-vertices"));
  ComponentScopes scopes;
  component_scopes(&scopes);
  ThmBody state = goal("graph-component-closed");
  Symbol g = state.x, c = component(X,Y), e = snd(X), op = require_graph_closed_vertices(s);
  Theorem definition = topology_opened(op,e,c);
  Symbol all = get_thm(definition)->f, w = fol_witness(all,false), a = fst(w), b = snd(w);
  ThmBody entry = topology_application(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
  Symbol h = both(g,entry.x);
  Theorem facts = topology_matched(logic_and_right(logic_assume(h)),both(set_in(set_upair(a,b),e),set_in(a,c)));
  Theorem typed = topology_implication("graph-edge-vertices",X,w,together(logic_extract(h,g),logic_and_left(facts)));
  Theorem before = fol_rewrite(logic_and_right(facts),component_member(X,Y,a));
  Theorem target = component_member(X,Y,b);
  Symbol choose = topology_application(get_thm(target)->f,boolean.And).y;
  Symbol set = fol_witness(choose,false);
  ThmBody row = topology_application(get_thm(fol_evaluate(set,fol_body(choose,false)))->f,boolean.Impl);
  Symbol guard = both(h,row.x);
  Theorem eligible = logic_and_right(logic_assume(guard));
  Theorem rootSide = every_at(logic_and_right(before),set,eligible);
  Theorem adj = logic_weaken(guard,logic_and_left(facts));
  Theorem reached = closed_step(e,set,w,logic_and_right(eligible),together(adj,rootSide));
  Theorem survey = fol_all_intro(choose,logic_curry(topology_matched(reached,row.y)));
  Theorem member = fol_rewrite_reverse(together(logic_and_right(typed),survey),target);
  Theorem closure = fol_rewrite_reverse(fol_all_intro(all,logic_curry(topology_matched(member,entry.y))),definition);
  Theorem result = topology_matched(together(component_subset(X,Y,g),closure),state.y);
  component_end(&scopes);
  return result;
}

#include "simple-words.inc"
#include "vertex-separation.inc"
#include "word-contact.inc"
#include "ear-support.inc"
#include "ear-word.inc"
#include "closed-side-partition.inc"
#include "component-partition.inc"
#include "cut-edge-parts.inc"
#include "connected-edge-case.inc"

TopologyDerivation topology_graph_paths_derivation(const char *name) {
  if (!strcmp(name,"graph-edge-vertices"))
    return graph_edge_vertices;
  if (!strcmp(name,"graph-active-edge-subgraph"))
    return graph_active_edge_subgraph;
  if (!strcmp(name,"graph-closed-side-edge-partition"))
    return graph_closed_side_edge_partition;
  if (!strcmp(name,"graph-disconnected-edge-parts"))
    return graph_disconnected_edge_parts;
  if (!strcmp(name,"graph-cut-edge-parts"))
    return graph_cut_edge_parts;
  if (!strcmp(name,"graph-connected-edge-case"))
    return graph_connected_edge_case;
  if (!strcmp(name,"graph-component-self"))
    return graph_component_self;
  if (!strcmp(name,"graph-component-least"))
    return graph_component_least;
  if (!strcmp(name,"graph-component-closed"))
    return graph_component_closed;
  if (!strcmp(name,"graph-component-equal"))
    return graph_component_equal;
  if (!strcmp(name,"graph-word-in-component"))
    return graph_word_in_component;
  if (!strcmp(name,"graph-component-path"))
    return graph_component_path;
  if (!strcmp(name,"graph-connected-crossing-edge"))
    return graph_connected_crossing_edge;
  if (!strcmp(name,"graph-induced-simple"))
    return graph_induced_simple;
  if (!strcmp(name,"graph-word-first-contact"))
    return graph_word_first_contact;
  if (!strcmp(name,"graph-external-ear-word"))
    return graph_external_ear_word;
  return NULL;
}
