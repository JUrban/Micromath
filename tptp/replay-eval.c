#include "replay-internal.h"
typedef struct {
  ClauseTree *tree;
  size_t parent,left,right;
  Theorem excluded;
} ExcludedBranch;
typedef struct {
  ExcludedBranch *nodes;
  size_t count;
  WalkMemo index;
} ClauseExclusions;

static ProofFixedY **replay_clause_scope(Replay *replay, Step *s,unsigned view);
static Theorem replay_instantiate_fact(Replay *replay, ProofFixedY **scope,Theorem fact,SplitGuard *g,Symbol arguments);
static Theorem replay_full_clause(Replay *replay, Step *s);
static Theorem replay_instantiate_at(Replay *replay, Step *s, Symbol arguments, Symbol guard);
static Theorem replay_instantiate_signed(Replay *replay, Step *s, IrNode *args, Symbol guard);
static Theorem replay_continuation(Replay *replay, IrNode *n, Symbol guard, unsigned depth,
                            Theorem *args, const Symbol *types, size_t count,
                            IrNode *annotation);
static Theorem replay_continuation_exclusion(Replay *replay, IrNode *n,Symbol guard,Symbol type,unsigned depth);
static Theorem replay_expansion(Replay *replay, IrNode *proofs, Symbol guard, unsigned depth,
                         bool disj, bool paired, Symbol a, Symbol b, Symbol ta,
                         Symbol tb, Theorem premise);
static Symbol replay_expansion_parts(Symbol op, bool negative, Symbol a, Symbol b,
                              Symbol *left, Symbol *right, bool *disj,
                              bool *paired, bool raw);
static Theorem replay_expansion_law(Symbol code, Symbol a, Symbol b, Symbol unused);
static Theorem replay_universal_lambda(Replay *replay, IrNode *n, Symbol guard, unsigned depth,
                                 Symbol expected);
static Theorem replay_component_assumption_rule(Replay *replay, Decl *d,bool negative);
static Theorem replay_apply_component(Replay *replay, Theorem t, Decl *d, IrNode *terms,
                                IrNode *proofs, Symbol guard, unsigned depth);
static Theorem replay_activate_clause(Replay *replay, Step *s,Theorem known,const Theorem *members,
                                Symbol guard,bool keep_scope);
static Theorem replay_apply_guarded_clause(Replay *replay, Step *s, IrNode *terms, IrNode *proofs,
                                     Symbol guard, unsigned depth);
static Theorem replay_clause_unit_descent(Replay *replay, ClauseTree *tree,size_t first,size_t target,
                                  Theorem premise,Theorem *excluded,size_t count);
static bool replay_proof_mentions(Replay *replay, IrNode *n,IrNode *name,unsigned depth,WalkMemo *memo);
static bool replay_unit_arguments(Replay *replay, IrNode *args,IrNode *name,size_t *pivot,IrNode **eta);
static bool replay_unit_body_supported(Replay *replay, IrNode *body,IrNode *name,unsigned depth);
static Theorem replay_unit_prefix_rule(Replay *replay, UnitPrefix **slot,Theorem rule,
                                Symbol **values,IrNode **arguments,size_t *count);
static Theorem replay_direct_clause_unit(Replay *replay, IrNode *n,Symbol guard,unsigned depth);
static Theorem replay_branch_fact(Replay *replay, Theorem t,Symbol data);
static bool replay_conflict_boundary(Replay *replay, IrNode *literals,Step *step);
static bool replay_enters_branch(Replay *replay, IrNode *literals,Step *step);
static size_t replay_split_member_index(Replay *replay, SplitGuard *guard,Symbol value);
static Theorem replay_discharge_split_conflict(Replay *replay, Theorem excluded,SplitGuard *guard,
                                        Symbol value,size_t count);
static Theorem replay_branch_support_law(Symbol base,Symbol restriction,Symbol extra);
static Theorem replay_prove_avatar_branch(Replay *replay, IrNode *p,IrNode *literals,Symbol value);
static ClauseTree *replay_delete_clause_leaf(Replay *replay, ClauseTree *t,size_t at);
static Theorem replay_exclude_deleted(Replay *replay, ClauseTree *old,ClauseTree *reduced,size_t at,
                               Theorem excluded,Theorem pivot);
static int replay_compare_ir_ids(const void *a,const void *b);
static bool replay_closed_unit_continuation(Replay *replay, IrNode *p);
static size_t replay_exclusion_index(Replay *replay, ClauseExclusions *view,ClauseTree *tree,size_t parent);
static Theorem replay_exclusion_at(ClauseExclusions *view,size_t i);
static Theorem replay_exclusion_regroup(Replay *replay, ClauseTree *tree,ClauseExclusions *view);
static Theorem replay_regroup_clause(Replay *replay, IrNode *p,IrNode *literals,Symbol value);
static Theorem replay_prove_signed_clause_impl(Replay *replay, IrNode *p, IrNode *literals, Symbol value,
                                    Step *step); /* below */
static ProofFixedY **replay_clause_scope(Replay *replay, Step *s,unsigned view) {
  /* Preparing model invariance is worthwhile for reused clauses. A single
   * consumer can apply the raw clause theorem without building that plan. */
  return s->name && replay->dependency_uses[s->name->id]>=4?&s->clause_instance[view]:NULL;
}
static Theorem replay_instantiate_fact(Replay *replay, ProofFixedY **scope,Theorem fact,SplitGuard *g,Symbol arguments) {
  if (arguments == X) return fact;
  Theorem fixed=g?split_guard_instance(g,arguments):0;
  Theorem result=scope?proof_application_fixed_y(scope,fact,arguments,g?1:0,&fixed):
    proof_application_instantiate_facts(fact,arguments,Y,g?1:0,&fixed);
  Symbol mask = g ? split_guard_value(g) : replay->C;
  ThmBody h=*get_thm(result);
  replay_require(replay, h.f==get_thm(fact)->f && h.x==mask && h.out==mask,
          "signed clause instance guard");
  return result;
}
/* Rare first-class/partial clause use: discharge the complete dependency
 * conjunction once, and retain this view alongside the compact guarded fact. */
static Theorem replay_full_clause(Replay *replay, Step *s) {
  if (!s->guard) {
    if(!s->tree || s->binders->n)return s->fact;
    /* A first-class/partial consumer requests the canonical balanced view
     * here. Full clause applications can use the inherited tree directly. */
    if(!s->full_fact)
      s->full_fact=theory_retain(replay_change(replay, s->fact,replay_clause(replay, s->literals)));
    return s->full_fact;
  }
  if (!s->full_fact) {
    ThmBody mask = *get_thm(split_guard_mask(s->guard));
    Theorem full = meet_curry(replay->C, mask.y, replay_positive_meet(s->fact));
    s->full_fact = theory_retain(replay_change(replay, full, s->full_value));
  }
  return s->full_fact;
}
static Theorem replay_instantiate_at(Replay *replay, Step *s, Symbol arguments, Symbol guard) {
  return replay_weaken(replay, replay_instantiate_fact(replay, replay_clause_scope(replay, s,1),replay_full_clause(replay, s),NULL,arguments),guard);
}
static Theorem replay_instantiate_signed(Replay *replay, Step *s, IrNode *args, Symbol guard) {
  replay_require(replay, !strcmp(args->name, "[]") && args->n == s->binders->n,
          "premise argument count");
  Symbol *a = replay_allocate(replay, args->n, sizeof(*a));
  for (size_t i = 0; i < args->n; ++i)
    a[i] = replay_object(replay, args->args[i], false);
  Theorem result = replay_instantiate_at(replay, s, replay_tuple(a, args->n), guard);
  free(a);
  return result;
}
/* Expansion rules consume checked branch assumptions directly. An inferred
 * annotation is resolved from the expansion's operand, never trusted. */
static Theorem replay_continuation(Replay *replay, IrNode *n, Symbol guard, unsigned depth,
                            Theorem *args, const Symbol *types, size_t count,
                            IrNode *annotation) {
  if (!count)
    return replay_change(replay, replay_eval(replay, n, guard, depth + 1), boolean.False);
  replay_require(replay, ir_is(n, "lam", 3) && ir_is(n->args[0], "h", 1),
          "expansion continuation lambda");
  Theorem t = *args;
  Symbol type=types?*types:replay_fact_claim(t);
  if (!ir_is(n->args[1], "$inferred", 0)) {
    type=replay_formula_type(replay, n->args[1]);
    t=replay_change(replay, t,replay_canonical_type(replay, type));
  }
  Binding b = {.name = n->args[0],
               .annotation = ir_is(n->args[1], "$inferred", 0) && annotation
                                 ? annotation
                                 : n->args[1],
               .value = type,
               .proof = t,
               .next = replay->bindings};
  replay_binding_push(replay, &b);
  Theorem result = replay_continuation(replay, n->args[2], guard, depth + 1, args + 1,
                                types ? types + 1 : NULL, count - 1, NULL);
  replay_binding_restore(replay, b.next);
  return result;
}
/* A case tree whose leaves immediately contradict existing hypotheses is
 * a proof of the negated disjunction. Assemble it directly with signed joins;
 * there is no reason to add every ancestor disjunction to each leaf's guard. */
static Theorem replay_continuation_exclusion(Replay *replay, IrNode *n,Symbol guard,Symbol type,unsigned depth) {
  if(depth>=replay->proof_depth_limit || !ir_is(n,"lam",3) || !ir_is(n->args[0],"h",1))return 0;
  if(type!=replay_canonical_type(replay, type))return 0;
  if(!ir_is(n->args[1],"$inferred",0) &&
     replay_canonical_type(replay, replay_formula_type(replay, n->args[1]))!=replay_canonical_type(replay, type))return 0;
  IrNode *body=n->args[2];
  if(!ir_is(body,"app",3) || !ir_is(body->args[1],"[]",0) ||
     strcmp(body->args[2]->name,"[]"))return 0;
  IrNode *head=body->args[0],*args=body->args[2];
  IrNode *evidence=NULL;
  if(args->n==1) {
    if(ir_is(head,"h",1) && head!=n->args[0] && args->args[0]==n->args[0])evidence=head;
    else if(head==n->args[0] && ir_is(args->args[0],"h",1) && args->args[0]!=head)evidence=args->args[0];
  }
  if(evidence) {
    BindingEntry *e=replay_binding_entry(replay, evidence,false);
    if(!e || !e->value || e->value->object || !e->value->proof)return 0;
    Theorem known=e->value->proof;
    if(replay_fact_claim(known)!=replay_neg(replay_canonical_type(replay, type)))return 0;
    ++replay->structural_case_nodes;return replay_weaken(replay, known,guard);
  }
  ThmBody h;
  if(!ir_is(head,"$or",0) || args->n!=3 || args->args[0]!=n->args[0] ||
     !replay_defined_head(replay, type,&h) || h.f!=boolean.Or)return 0;
  /* Preserve shadowing even though this hypothetical disjunction is never
   * materialized as a fact. A descendant may not borrow an outer namesake. */
  Binding blocked={.name=n->args[0],.value=type,.next=replay->bindings};replay_binding_push(replay, &blocked);
  Theorem left=replay_continuation_exclusion(replay, args->args[1],guard,h.x,depth+1);
  Theorem right=left?replay_continuation_exclusion(replay, args->args[2],guard,h.y,depth+1):0;
  replay_binding_restore(replay, blocked.next);
  if(!right)return 0;
  Symbol a,b;bool an,bn;replay_literal_parts(replay, h.x,&a,&an);replay_literal_parts(replay, h.y,&b,&bn);
  unsigned signs=an+2*bn;
  Theorem shape=signed_import(signs,proof_app(boolean.Or,h.x,h.y),a,b);
  ++replay->structural_case_nodes;return signed_join(signs,shape,left,right,NULL);
}
static Theorem replay_expansion(Replay *replay, IrNode *proofs, Symbol guard, unsigned depth,
                         bool disj, bool paired, Symbol a, Symbol b, Symbol ta,
                         Symbol tb, Theorem premise) {
  replay_require(replay, proofs->n == (disj ? 3 : 2), "Boolean expansion argument count");
  Symbol combined = term(disj ? boolean.Or : boolean.And, a, b);
  premise = replay_change(replay, premise, combined);
  if (!disj) {
    MeetDescent descent=meet_prepare_descent();
    Theorem children=meet_descend_both(&descent,replay_positive_meet(premise),proof_app(boolean.And,a,b));
    Theorem args[] = {replay_encode_meet(replay, children),replay_encode_meet(replay, children+1)};
    Symbol types[] = {ta, tb};
    return replay_continuation(replay, proofs->args[1], guard, depth, args, types, 2, NULL);
  }
  Symbol parts[] = {a, b}, types[] = {ta, tb};
  Theorem excluded[2];
  for (size_t i = 0; i < 2; ++i) {
    if(!paired && (excluded[i]=replay_continuation_exclusion(replay, proofs->args[i+1],guard,types[i],depth+1)))
      continue;
    Symbol atom;
    bool negative;
    replay_literal_parts(replay, parts[i], &atom, &negative);
    Theorem mask = proof_app(signed_filter(negative), guard, atom);
    Symbol g = get_thm(mask)->out;
    MaskFrame frame = {.value=g, .parent=guard, .definition=mask, .outer=replay->masks};
    replay_mask_push(replay, &frame);
    Theorem args[2] = {signed_block(mask), 0};
    size_t count = 1;
    Symbol argument_types[2] = {types[i], 0};
    if (paired) {
      ThmBody h;
      replay_require(replay, !negative && replay_defined_head(replay, atom, &h) && h.f == boolean.And,
              "paired Boolean branch");
      Theorem parent = args[0];
      args[0] =
          replay_encode_meet(replay, meet_chain(parent, meet_projection(h.x, h.y, false)));
      args[1] =
          replay_encode_meet(replay, meet_chain(parent, meet_projection(h.x, h.y, true)));
      ThmBody type;
      replay_require(replay, replay_defined_head(replay, types[i], &type) && type.f == boolean.And,
              "branch conjunction type");
      argument_types[0] = type.x;
      argument_types[1] = type.y;
      count = 2;
    }
    Theorem zero = replay_zero_of(replay, replay_continuation(replay, proofs->args[i + 1], g, depth, args,
                                        argument_types, count, NULL));
    replay_mask_pop(replay, &frame);
    zero = proof_as_application(proof_trans(zero, proof_equation(mask)),
                                signed_filter(negative), guard, atom);
    excluded[i] = signed_finish(guard, atom, !negative, zero);
  }
  Symbol aa, bb;
  bool an, bn;
  replay_literal_parts(replay, a, &aa, &an);
  replay_literal_parts(replay, b, &bb, &bn);
  unsigned signs = an + 2 * bn;
  Theorem shape = signed_import(signs, proof_app(boolean.Or, a, b), aa, bb);
  Theorem no = signed_join(signs, shape, excluded[0], excluded[1], NULL);
  return replay_refute(replay, premise, no);
}
static Symbol replay_expansion_parts(Symbol op, bool negative, Symbol a, Symbol b,
                              Symbol *left, Symbol *right, bool *disj,
                              bool *paired, bool raw) {
  *paired = prover_library_matches(op, LIB_IFF);
  if (*paired) {
    *left = term(boolean.And, a,
                 negative ? (raw ? unary(boolean.Not, b) : replay_neg(b)) : b);
    *right = term(boolean.And, (raw ? unary(boolean.Not, a) : replay_neg(a)),
                  negative ? b : (raw ? unary(boolean.Not, b) : replay_neg(b)));
    *disj = true;
  } else {
    if (op == boolean.Impl)
      a = (raw ? unary(boolean.Not, a) : replay_neg(a));
    *disj = op != boolean.And;
    if (negative) {
      a = (raw ? unary(boolean.Not, a) : replay_neg(a));
      b = (raw ? unary(boolean.Not, b) : replay_neg(b));
      *disj = !*disj;
    }
    *left = a;
    *right = b;
  }
  return term(*disj ? boolean.Or : boolean.And, *left, *right);
}
static Theorem replay_expansion_law(Symbol code, Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  Symbol op = code / 2;
  bool negative = code % 2, disj, paired;
  Symbol left, right;
  Symbol input = term(op, a, b);
  if (negative)
    input = unary(boolean.Not, input);
  Symbol target = replay_expansion_parts(op, negative, a, b, &left, &right, &disj,
                                  &paired, false),
         atoms[] = {a, b};
  return boolean_equation(input, target, 2, atoms);
}
/* A universal proof uses the actual counterexample, not a fresh opaque
 * individual. Adjacent object lambdas use one balanced tuple witness. */
static Theorem replay_universal_lambda(Replay *replay, IrNode *n, Symbol guard, unsigned depth,
                                 Symbol expected) {
  replay_require(replay, expected != UINT64_MAX, "object lambda needs a universal type");
  Theorem exposed=replay_formula_head(replay, expected);
  Symbol quantified=get_thm(exposed)->f;
  Symbol body = fol_body(quantified, false), w = fol_witness(quantified, false);
  size_t count = 0;
  IrNode *p = n;
  while (ir_is(p, "lam", 3) && ir_is(p->args[0], "$VAR", 1)) {
    replay_require(replay, ir_is(p->args[1], "$i", 0), "individual lambda sort");
    ++count;
    p = p->args[2];
  }
  replay_require(replay, count != 0, "individual lambda required");
  Binding *saved = replay->bindings, *bs = replay_allocate(replay, count, sizeof(*bs));
  Symbol *values = replay_allocate(replay, count, sizeof(*values));
  replay_selectors(w, values, count);
  for (size_t i = 0; i < count; ++i, n = n->args[2]) {
    for (size_t j = 0; j < i; ++j)
      replay_require(replay, bs[j].name != n->args[0], "duplicate individual lambda");
    bs[i] = (Binding){.name = n->args[0], .value = values[i],
                      .object = true, .depth = replay->context_depth, .next = replay->bindings};
    replay_binding_push(replay, bs + i);
  }
  Symbol at = get_thm(fol_evaluate(w, body))->f;
  Theorem t = replay_positive_meet(replay_change(replay, replay_eval_expected(replay, p, guard, depth + 1, at), at));
  t = meet_all_intro(quantified, t);
  t = meet_rewrite(t,proof_symm(exposed));
  replay_binding_restore(replay, saved);
  free(values);
  free(bs);
  return t;
}
Decl *replay_split_reference(Replay *replay, IrNode *n) {
  if (!n || n->n || n->id >= replay->input_ir->count || replay->input_ir->nodes[n->id] != n)
    return NULL;
  size_t i = replay->split_index[n->id];
  return i ? replay->decls + i - 1 : NULL;
}
/* A component owns one prepared rule per polarity actually consumed.
 * Always derive it in the bridge's original model; branch specialization is
 * a separate checked operation. */
static Theorem replay_component_assumption_rule(Replay *replay, Decl *d,bool negative) {
  if(d->component_transport[negative])return d->component_transport[negative];
  Symbol base=get_thm(d->component_bridge)->x;
  Symbol source=negative?replay_neg(d->op):d->op,target=negative?replay_neg(d->component_value):d->component_value;
  Symbol atom;bool sign;replay_literal_parts(replay, source,&atom,&sign);
  Theorem mask=proof_app(signed_filter(sign),base,atom);
  Theorem bridge=d->component_bridge;
  if(negative)bridge=meet_eq_congruence(boolean.Not,bridge,bridge);
  bridge=signed_weaken(bridge,mask);
  ThmBody ends=*get_thm(theory_node(get_thm(bridge)->y).definition);
  Theorem assumed=replay_positive_meet(signed_block(mask));
  assumed=meet_rewrite(assumed,replay_formula_equal(replay, get_thm(assumed)->y,ends.x));
  d->component_transport[negative]=theory_retain(replay_change(replay, replay_encode_meet(replay, meet_eq_rewrite(assumed,bridge)),target));
  return d->component_transport[negative];
}
/* A split hypothesis has a clause-continuation type in Isinglass, but its
 * Micromath value remains the closed disjunction throughout SAT reasoning. */
static Theorem replay_apply_component(Replay *replay, Theorem t, Decl *d, IrNode *terms,
                                IrNode *proofs, Symbol guard, unsigned depth) {
  IrNode *c = d->component;
  if (replay->use_split_model) {
    Theorem bridge=replay_weaken(replay, replay_model_fact(replay, d->component_bridge),guard);
    t=replay_encode_meet(replay, meet_eq_rewrite(replay_positive_meet(t),bridge));
  }
  replay_require(replay, terms->n == c->args[0]->n, "component argument count");
  if (terms->n)
    t = replay_all_apply(replay, t, NULL, terms);
  if (!proofs->n)
    return t;
  replay_require(replay, proofs->n == c->args[1]->n, "component continuation argument count");
  ClauseTree *tree = replay_clause_tree(replay, replay_fact_claim(t), c->args[1]->n);
  Theorem *args = replay_allocate(replay, proofs->n, sizeof(*args));
  for (size_t i = 0; i < proofs->n; ++i)
    args[i] = replay_eval(replay, proofs->args[i], guard, depth + 1);
  size_t count = 0;
  Theorem excluded = replay_refute_clause(replay, tree, args, &count, proofs->n);
  replay_require(replay, count == proofs->n, "component literal count");
  Theorem result = replay_refute(replay, t, excluded);
  free(args);
  replay_free_tree(tree);
  return result;
}
static Theorem replay_activate_clause(Replay *replay, Step *s,Theorem known,const Theorem *members,
                                Symbol guard,bool keep_scope) {
  Theorem branch_inclusion=replay->branch_support?split_guard_inclusion(replay->split_guards,replay->active_split_guard,s->guard):0;
  if(branch_inclusion) {
    Theorem inclusion=meet_chain(replay->branch_support,branch_inclusion);

    known=replay_encode_meet(replay, meet_chain(inclusion,replay_positive_meet(known)));
    if(!keep_scope)known=replay_weaken(replay, known,guard);
  } else if (replay->active_split_guard == s->guard)
    known = replay_weaken(replay, known, guard);
  else {
    Theorem inclusion = replay->active_split_guard
        ? split_guard_inclusion(replay->split_guards, replay->active_split_guard, s->guard) : 0;
    if (inclusion)
      inclusion = replay_weaken(replay, inclusion, guard);
    else {
      Theorem base = replay_weaken(replay, split_guard_base(replay->base_guard), guard);
      inclusion = split_guard_conjoin(s->guard, base, members);
    }
    if (get_thm(known)->x != guard)
      known = replay_encode_meet(replay, meet_chain(inclusion, replay_positive_meet(known)));
  }
  return known;
}
/* First-order applications consume split assumptions as guard evidence,
 * rather than as leaves in the clause tree. The original proof supplies these
 * assumptions; none is asserted from Vampire's SAT branch assignment. */
static Theorem replay_apply_guarded_clause(Replay *replay, Step *s, IrNode *terms, IrNode *proofs,
                                     Symbol guard, unsigned depth) {
  replay_require(replay, terms->n == s->binders->n, "guarded clause object argument count");
  Symbol *values = replay_allocate(replay, terms->n, sizeof(*values));
  for (size_t i = 0; i < terms->n; ++i)
    values[i] = replay_object(replay, terms->args[i], false);
  Theorem known = replay_instantiate_fact(replay, replay_clause_scope(replay, s,0),s->fact,s->guard,replay_tuple(values,terms->n));
  free(values);
  Theorem *plain = replay_allocate(replay, s->plain_count, sizeof(*plain));
  size_t count = split_guard_size(s->guard), at = 0;
  Theorem *members = replay_allocate(replay, count, sizeof(*members));
  IrNode *unit=NULL;
  for (size_t i = 0; i < proofs->n; ++i) {
    if(s->plain_count==1 && s->activation[i]==SIZE_MAX &&
       ir_is(proofs->args[i],"lam",3) && ir_is(proofs->args[i]->args[0],"h",1)) {
      unit=proofs->args[i]; ++at; continue;
    }
    Theorem t = replay_eval(replay, proofs->args[i], guard, depth + 1);
    if (s->activation[i] == SIZE_MAX) plain[at++] = t;
    else {
      size_t k = s->activation[i];
      members[k] = replay_positive_meet(replay_change(replay, t, split_guard_literal(s->guard, k)));
    }
  }
  replay_require(replay, at == s->plain_count, "guarded clause proof argument count");
  known=replay_activate_clause(replay, s,known,members,guard,unit!=NULL);
  if(unit) {
    Symbol type=replay_fact_claim(known);
    Theorem result=replay_continuation(replay, unit,guard,depth,&known,&type,1,NULL);
    free(plain);free(members);return result;
  }
  ClauseTree *tree = replay_clause_tree(replay, replay_fact_claim(known), s->plain_count);
  size_t index = 0;
  Theorem excluded = replay_refute_clause(replay, tree, plain, &index, s->plain_count);
  replay_require(replay, index == s->plain_count, "guarded clause literal count");
  Theorem result = replay_refute(replay, known, excluded);
  replay_free_tree(tree); free(plain); free(members);
  return result;
}
/* A RUP let often proves a unit by assuming its opposite, applying a clause
 * to that hypothesis and already known exclusions, and closing the mask.
 * The basic SAT descent proves the same unit directly. Clause shapes and
 * packed arguments are shared; the other hypotheses stay in their scope. */
static Theorem replay_clause_unit_descent(Replay *replay, ClauseTree *tree,size_t first,size_t target,
                                  Theorem premise,Theorem *excluded,size_t count) {
  if(!tree->left)return premise;
  size_t middle=first+tree->left->count;
  bool right=target>=middle;
  size_t at=right?first:middle;
  ClauseTree *sibling=right?tree->left:tree->right;
  Theorem known=replay_refute_clause(replay, sibling,excluded,&at,count);
  Theorem next=signed_unit(tree->signs,tree->shape,known,premise,right,&tree->packing);
  return replay_clause_unit_descent(replay, right?tree->right:tree->left,right?middle:first,
                             target,next,excluded,count);
}
/* Conservative lexical independence test, memoized only during this syntax
 * walk. A shadowed occurrence also declines the shortcut; the interpreter
 * remains responsible for such proofs. This is not a theorem cache. */
static bool replay_proof_mentions(Replay *replay, IrNode *n,IrNode *name,unsigned depth,WalkMemo *memo) {
  if(n==name || depth>=replay->proof_depth_limit)return true;
  uint64_t found=replay_walk_entry(replay, memo,n->id)->value;
  if(found)return found==2;
  bool yes=false;
  for(size_t i=0;i<n->n && !yes;++i)yes=replay_proof_mentions(replay, n->args[i],name,depth+1,memo);
  replay_walk_entry(replay, memo,n->id)->value=yes?2:1;return yes;
}
static bool replay_unit_arguments(Replay *replay, IrNode *args,IrNode *name,size_t *pivot,IrNode **eta) {
  WalkMemo memo={0};bool supported=true;
  for(size_t i=0;i<args->n;++i) {
    IrNode *a=args->args[i];
    if(!replay_proof_mentions(replay, a,name,0,&memo))continue;
    if(*pivot!=SIZE_MAX) {supported=false;break;}
    if(a==name) {*pivot=i;continue;}
    if(!ir_is(a,"lam",3) || !ir_is(a->args[0],"h",1) ||
       a->args[0]==name || ir_is(a->args[1],"$inferred",0)) {supported=false;break;}
    IrNode *end=a->args[2];
    if(!ir_is(end,"app",3) || !ir_is(end->args[1],"[]",0) ||
       strcmp(end->args[2]->name,"[]") || end->args[2]->n!=1 ||
       !((end->args[0]==a->args[0] && end->args[2]->args[0]==name) ||
         (end->args[0]==name && end->args[2]->args[0]==a->args[0]))) {supported=false;break;}
    *pivot=i;*eta=a;
  }
  free(memo.entries);return supported && *pivot!=SIZE_MAX;
}
/* Reject unsupported continuation shapes before proving any let-bound
 * premise. Otherwise a failed shortcut would duplicate the interpreter's
 * entire proof of that premise. */
static bool replay_unit_body_supported(Replay *replay, IrNode *body,IrNode *name,unsigned depth) {
  if(depth>=replay->proof_depth_limit)return false;
  if(ir_is(body,"let",4)) {
    if(!ir_is(body->args[0],"h",1) || body->args[0]==name)return false;
    WalkMemo memo={0};bool dependent=replay_proof_mentions(replay, body->args[2],name,0,&memo);free(memo.entries);
    return !dependent && replay_unit_body_supported(replay, body->args[3],name,depth+1);
  }
  if(!ir_is(body,"app",3) || body->args[0]->n || strcmp(body->args[2]->name,"[]"))return false;
  size_t k=replay->step_index[body->args[0]->id];
  if(k==SIZE_MAX || !replay->steps[k].fact || replay->steps[k].formula)return false;
  IrNode *args=body->args[2];
  if(!replay->steps[k].guard && replay->steps[k].literals->n==1 && args->n==1 && ir_is(args->args[0],"lam",3) &&
     ir_is(args->args[0]->args[2],"app",3) && !args->args[0]->args[2]->args[0]->n)
    return args->args[0]->args[0]!=name && replay_unit_body_supported(replay, args->args[0]->args[2],name,depth+1);
  size_t pivot=SIZE_MAX;IrNode *eta=NULL;return replay_unit_arguments(replay, args,name,&pivot,&eta);
}
/* A frequently used transition often keeps a wide parameter prefix fixed.
 * Specialize that prefix once, leaving the balanced suffix universally free.
 * Keep only the current prefix at each level, not a cache of ground proofs.
 * Four observed uses avoid paying for one-off substitutions. */
static Theorem replay_unit_prefix_rule(Replay *replay, UnitPrefix **slot,Theorem rule,
                                Symbol **values,IrNode **arguments,size_t *count) {
  if(*count<8)return rule;
  size_t left=(*count+1)/2;
  /* Ground terms depend on the interpretation Y, never on the residual X.
   * A free object parameter could be captured by the later specialization. */
  for(size_t i=0;i<left;++i)if(term_support(replay->layouts,arguments[i]).count)return rule;
  Symbol prefix=replay_tuple(*values,left);
  UnitPrefix *p=*slot;
  if(!p || p->prefix!=prefix) {
    replay_release_unit_prefix(p);
    p=*slot=replay_allocate(replay, 1,sizeof(*p));p->prefix=prefix;p->uses=1;
    return rule;
  }
  if(p->uses<4)++p->uses;
  if(p->uses<4)return rule;
  if(!p->rule) {
    p->rule=theory_retain(proof_application_instantiate_facts(
        rule,term(boolean.Pair,prefix,X),Y,0,NULL));
    ++replay->unit_prefix_builds;
  }
  ++replay->unit_prefix_uses;*values+=left;*count-=left;
  return replay_unit_prefix_rule(replay, &p->tail,p->rule,values,arguments+left,count);
}
static Theorem replay_direct_clause_unit(Replay *replay, IrNode *n,Symbol guard,unsigned depth) {
  if(depth>=replay->proof_depth_limit)return 0;
  if(!ir_is(n,"lam",3) || !ir_is(n->args[0],"h",1) ||
     ir_is(n->args[1],"$inferred",0))return 0;
  IrNode *body=n->args[2];
  if(ir_is(body,"let",4) && ir_is(body->args[0],"h",1) && body->args[0]!=n->args[0]) {
    if(!replay_unit_body_supported(replay, body,n->args[0],depth+1))return 0;
    WalkMemo memo={0};bool dependent=replay_proof_mentions(replay, body->args[2],n->args[0],0,&memo);
    free(memo.entries);
    if(dependent)return 0;
    Symbol type=replay_formula_type(replay, body->args[1]);
    Theorem known=replay_change(replay, replay_eval_expected(replay, body->args[2],guard,depth+1,type),replay_canonical_type(replay, type));
    Binding b={.name=body->args[0],.annotation=body->args[1],.value=type,.proof=known,.next=replay->bindings};
    replay_binding_push(replay, &b);
    IrNode *parts[]={n->args[0],n->args[1],body->args[3]};IrNode inner=*n;inner.args=parts;
    Theorem result=replay_direct_clause_unit(replay, &inner,guard,depth+1);
    replay_binding_restore(replay, b.next);return result;
  }
  if(!ir_is(body,"app",3) || body->args[0]->n || strcmp(body->args[1]->name,"[]") ||
     strcmp(body->args[2]->name,"[]"))return 0;
  size_t k=replay->step_index[body->args[0]->id];
  if(k==SIZE_MAX)return 0;
  Step *s=replay->steps+k;IrNode *args=body->args[2];
  if(!s->fact || s->formula || body->args[1]->n!=s->binders->n || !s->literals->n ||
     args->n!=s->literals->n)return 0;
  /* A unit premise often encloses the entire next resolution in a
   * continuation. Bind that proved premise before deriving the requested
   * unit, without ever assuming the opposite of the requested conclusion. */
  if(!s->guard && s->literals->n==1 && ir_is(args->args[0],"lam",3) &&
     ir_is(args->args[0]->args[2],"app",3) && !args->args[0]->args[2]->args[0]->n) {
    IrNode *cont=args->args[0];
    if(!replay_unit_body_supported(replay, cont->args[2],n->args[0],depth+1))return 0;
    if(!ir_is(cont->args[0],"h",1) || cont->args[0]==n->args[0] ||
       ir_is(cont->args[1],"$inferred",0) || !ir_is(cont->args[2],"app",3) ||
       cont->args[2]->args[0]->n)return 0;
    Theorem known=replay_instantiate_signed(replay, s,body->args[1],guard);
    Symbol type=replay_formula_type(replay, cont->args[1]);
    if(replay_canonical_type(replay, type)!=replay_fact_claim(known))return 0;
    Binding b={.name=cont->args[0],.annotation=cont->args[1],.value=type,
               .proof=known,.next=replay->bindings};
    replay_binding_push(replay, &b);
    IrNode *parts[]={n->args[0],n->args[1],cont->args[2]};
    IrNode inner=*n;inner.args=parts;
    Theorem result=replay_direct_clause_unit(replay, &inner,guard,depth+1);
    replay_binding_restore(replay, b.next);
    if(result)++replay->unit_cut_applications;
    return result;
  }
  size_t pivot=SIZE_MAX;IrNode *eta=NULL;
  if(!replay_unit_arguments(replay, args,n->args[0],&pivot,&eta))return 0;
  if(s->guard && s->activation[pivot]!=SIZE_MAX)return 0;
  if(!s->guard && args->n==2 && guard==replay->C && replay->dependency_uses[s->name->id]>=4) {
    if(!s->tree)s->tree=replay_clause_tree(replay, replay_fact_claim(s->fact),s->literals->n);
    Theorem result;
    Theorem evidence=replay_eval(replay, args->args[!pivot],guard,depth+1);
    if(!s->unit_rule[pivot]) {
      ClauseTree *other=pivot?s->tree->left:s->tree->right;
      Theorem mask=proof_app(signed_filter(!other->negative),replay->C,other->atom);
      s->unit_rule[pivot]=theory_retain(signed_unit(s->tree->signs,s->tree->shape,
          signed_block(mask),signed_weaken(s->fact,mask),pivot,&s->tree->packing));
    }
    Symbol *values=replay_allocate(replay, body->args[1]->n,sizeof(*values));
    for(size_t i=0;i<body->args[1]->n;++i)values[i]=replay_object(replay, body->args[1]->args[i],false);
    Symbol *remaining=values;size_t count=body->args[1]->n;
    Theorem rule=replay_unit_prefix_rule(replay, &s->unit_prefix[pivot],s->unit_rule[pivot],&remaining,body->args[1]->args,&count);
    result=proof_application_fixed_y(&s->unit_instance[pivot],rule,replay_tuple(remaining,count),1,&evidence);
    free(values);
    Symbol literal=replay_fact_claim(result);
    if(get_thm(result)->out!=replay->C || get_thm(result)->x!=replay->C ||
       replay_canonical_type(replay, replay_formula_type(replay, n->args[1]))!=replay_neg(literal) ||
       (eta && replay_canonical_type(replay, replay_formula_type(replay, eta->args[1]))!=literal))return 0;
    ++replay->prepared_unit_applications;++replay->direct_unit_propagations;
    return result;
  }
  size_t count=s->guard?s->plain_count:args->n;
  Theorem *excluded=replay_allocate(replay, count,sizeof(*excluded));
  Theorem known;
  if(s->guard) {
    Symbol *values=replay_allocate(replay, body->args[1]->n,sizeof(*values));
    for(size_t i=0;i<body->args[1]->n;++i)values[i]=replay_object(replay, body->args[1]->args[i],false);
    known=replay_instantiate_fact(replay, replay_clause_scope(replay, s,0),s->fact,s->guard,replay_tuple(values,body->args[1]->n));free(values);
    Theorem *members=replay_allocate(replay, split_guard_size(s->guard),sizeof(*members));
    size_t at=0,selected=0;
    for(size_t i=0;i<args->n;++i) {
      if(i==pivot) {selected=at++;continue;}
      Theorem evidence=replay_eval(replay, args->args[i],guard,depth+1);
      if(s->activation[i]==SIZE_MAX)excluded[at++]=evidence;
      else {
        size_t k=s->activation[i];
        members[k]=replay_positive_meet(replay_change(replay, evidence,split_guard_literal(s->guard,k)));
      }
    }
    replay_require(replay, at==count,"guarded unit operands");pivot=selected;
    known=replay_activate_clause(replay, s,known,members,guard,false);free(members);
    ++replay->guarded_unit_propagations;
  } else {
    known=replay_instantiate_signed(replay, s,body->args[1],guard);
    for(size_t i=0;i<count;++i)if(i!=pivot)excluded[i]=replay_eval(replay, args->args[i],guard,depth+1);
  }
  ClauseTree *instance=(s->binders->n || s->guard || replay_fact_claim(known)!=replay_fact_claim(s->fact))?
                       replay_clause_tree(replay, replay_fact_claim(known),count):NULL;
  if(!instance && !s->tree)s->tree=replay_clause_tree(replay, replay_fact_claim(s->fact),count);
  ClauseTree *tree=instance?instance:s->tree,*leaf=tree;
  size_t position=pivot;
  while(leaf->left) {
    if(position<leaf->left->count)leaf=leaf->left;
    else {position-=leaf->left->count;leaf=leaf->right;}
  }
  Symbol literal=leaf->negative?replay_neg(leaf->atom):leaf->atom;
  if(replay_canonical_type(replay, replay_formula_type(replay, n->args[1]))!=replay_neg(literal) ||
     (eta && replay_canonical_type(replay, replay_formula_type(replay, eta->args[1]))!=literal)) {replay_free_tree(instance);free(excluded);return 0;}
  Theorem result=replay_clause_unit_descent(replay, tree,0,pivot,known,excluded,count);

  replay_free_tree(instance);
  free(excluded);++replay->direct_unit_propagations;
  return replay_change(replay, result,literal);
}
Theorem replay_eval_expected(Replay *replay, IrNode *n, Symbol guard, unsigned depth,
                             Symbol expected) {
  replay_require(replay, depth < replay->proof_depth_limit, "proof nesting limit (--proof-depth)");
  if (replay->use_split_model && expected != UINT64_MAX) {
    DeclSymbol *entry=replay_decl_symbol(replay, expected);
    if(entry && entry->component) {
      Decl *d=replay->decls+entry->component-1;
      Theorem t=replay_eval_expected(replay, n,guard,depth+1,replay_model_value(replay, d->component_value));
      if(replay_fact_claim(t)==expected)return t;
      t=replay_change(replay, t,replay_model_value(replay, d->component_value));
      if(!d->component_reverse) {
        ThmBody ends=*get_thm(theory_node(get_thm(d->component_bridge)->y).definition);
        d->component_reverse=theory_retain(meet_rewrite(d->component_bridge,eq_symmetric_values(ends.x,ends.y)));
      }
      Theorem eq=replay_weaken(replay, replay_model_fact(replay, d->component_reverse),guard);
      return replay_encode_meet(replay, meet_eq_rewrite(replay_positive_meet(t),eq));
    }
  }
  if (ir_is(n, "h", 1))
    return replay_weaken(replay, replay_binding(replay, n, false)->proof, guard);
  if (ir_is(n, "lam", 3)) {
    if (ir_is(n->args[0], "$VAR", 1))
      return replay_universal_lambda(replay, n, guard, depth, expected);
    IrNode *eta=n->args[2];
    if(ir_is(n->args[0],"h",1) && !ir_is(n->args[1],"$inferred",0) &&
       ir_is(eta,"app",3) && eta->args[0]==n->args[0] &&
       ir_is(eta->args[1],"[]",0) && !strcmp(eta->args[2]->name,"[]") &&
       eta->args[2]->n==1 && ir_is(eta->args[2]->args[0],"h",1) &&
       eta->args[2]->args[0]!=n->args[0]) {
      Theorem known=replay_binding(replay, eta->args[2]->args[0],false)->proof;
      if(replay_canonical_type(replay, replay_formula_type(replay, n->args[1]))==replay_neg(replay_fact_claim(known)))
        return replay_weaken(replay, known,guard);
    }
    Theorem direct=replay_direct_clause_unit(replay, n,guard,depth);
    if(direct)return direct;
    replay_require(replay, ir_is(n->args[0], "h", 1),
            "unexpected object lambda inside clause proof");
    Symbol value, atom;
    if (ir_is(n->args[1], "$inferred", 0)) {
      ThmBody h;
      replay_require(replay, expected != UINT64_MAX && replay_defined_head(replay, expected, &h) &&
                  (h.f == boolean.Not || h.f == boolean.Impl),
              "inferred lambda needs an expected function type");
      value = h.x;
    } else
      value = replay_formula_type(replay, n->args[1]);
    Symbol type = value;
    value = replay_canonical_type(replay, value);
    bool negative;
    replay_literal_parts(replay, value, &atom, &negative);
    Theorem mask = proof_app(signed_filter(negative), guard, atom);
    Symbol g = get_thm(mask)->out;
    MaskFrame frame = {.value=g, .parent=guard, .definition=mask, .outer=replay->masks};
    replay_mask_push(replay, &frame);
    Binding b = {.name = n->args[0],
                 .annotation = n->args[1],
                 .value = type,
                 .proof = signed_block(mask),
                 .next = replay->bindings};
    replay_binding_push(replay, &b);
    Theorem body = replay_eval(replay, n->args[2], g, depth + 1);
    replay_binding_restore(replay, b.next);
    replay_mask_pop(replay, &frame);
    if (replay_fact_claim(body) != boolean.False) {
      body = replay_positive_meet(body);
      Symbol assumption = negative ? unary(boolean.Not, atom) : atom;
      if (negative) {
        Theorem expand =
            proof_trans(proof_equation(mask),
                        proof_expand(signed_filter(true), guard, atom));
        Theorem right =
            proof_rewrite_arguments(body, expand, proof_refl(get_thm(body)->y));
        body = proof_as_application(
            proof_trans(proof_symm(expand), proof_equation(right)), boolean.And,
            term(boolean.And, guard, assumption), get_thm(body)->y);
      }
      return replay_encode_meet(replay, meet_curry(guard, assumption, body));
    }
    Theorem zero = replay_zero_of(replay, body);
    zero = proof_as_application(proof_trans(zero, proof_equation(mask)),
                                signed_filter(negative), guard, atom);
    return signed_finish(guard, atom, !negative, zero);
  }
  if (ir_is(n, "let", 4)) {
    replay_require(replay, ir_is(n->args[0], "h", 1), "proof let binding expected");
    Symbol value = replay_formula(replay, n->args[1]);
    Theorem t = replay_eval_expected(replay, n->args[2], guard, depth + 1, value);
    if (ir_is(n->args[1], "!", 2) || ir_is(n->args[1], "?", 2)) {
      t = replay_positive_meet(t);
      t = meet_rewrite(t, replay_formula_equal(replay, get_thm(t)->y, value));
    } else
      t = replay_change(replay, t, value);
    Binding b = {.name = n->args[0],
                 .annotation = n->args[1],
                 .value = replay_formula_type(replay, n->args[1]),
                 .proof = t,
                 .next = replay->bindings};
    replay_binding_push(replay, &b);
    t = replay_eval(replay, n->args[3], guard, depth + 1);
    replay_binding_restore(replay, b.next);
    return t;
  }
  if (ir_is(n, "rewrite", 4))
    return replay_rewritten(replay, n, guard, depth + 1);
  replay_require(replay, ir_is(n, "app", 3), "unsupported proof node");
  IrNode *head = n->args[0], *terms = n->args[1], *proofs = n->args[2];
  replay_require(replay, !strcmp(terms->name, "[]") && !strcmp(proofs->name, "[]"),
          "application lists expected");
  if (ir_is(head, "$ex", 0) || ir_is(head, "$nall", 0)) {
    bool exists = ir_is(head, "$ex", 0);
    replay_require(replay, !terms->n && proofs->n == 2, "quantifier expansion signature");
    Theorem t = replay_expose_formula(replay, replay_eval(replay, proofs->args[0], guard, depth + 1));
    replay_require(replay, replay_negative_fact(t) != exists, "quantifier expansion polarity");
    Symbol q = get_thm(t)->y, body = fol_body(q, exists),
           w = fol_witness(q, exists);
    Theorem law =
        exists ? quant_exists_witness(body) : quant_all_counterexample(body);
    law = proof_trans(
        fol_equal(q, exists ? quant_exists(body) : quant_all(body)), law);
    law = proof_trans(law, fol_evaluate(w, body));
    t = proof_rewrite_arguments(t, proof_refl(guard), law);
    t = exists ? replay_encode_meet(replay, t) : t;
    IrNode *syntax = NULL;
    if (ir_is(proofs->args[0], "h", 1))
      syntax = replay_binding(replay, proofs->args[0], false)->annotation;
    if (!exists && syntax && ir_is(syntax, "~", 1))
      syntax = syntax->args[0];
    QuantBlock block = {0};
    if (syntax && ir_is(syntax, exists ? "?" : "!", 2))
      block = replay_quant_block(replay, syntax);
    Symbol first = w, residual = replay_fact_claim(t);
    if (block.count) {
      Symbol *values = replay_allocate(replay, block.count, sizeof(*values));
      replay_selectors(w, values, block.count);
      first = values[0];
      free(values);
      residual = replay_residual_formula(replay, &block, &first, 1);
      if (!exists)
        residual = replay_neg(residual);
      t = replay_residual_witness(replay, t, &block, w, residual);
    }
    IrNode *branch = proofs->args[1];
    replay_require(replay, ir_is(branch, "lam", 3) && ir_is(branch->args[0], "$VAR", 1) &&
                ir_is(branch->args[1], "$i", 0),
            "quantifier witness lambda");
    for (Binding *p = replay->bindings; p; p = p->next)
      replay_require(replay, p->name != branch->args[0],
              "quantifier witness captures variable");
    Binding *saved = replay->bindings;
    Binding prefix = {0};
    if (block.count) {
      prefix = (Binding){.name = block.binders[0]->args[0],
                         .value = first,
                         .object = true,
                         .next = replay->bindings};
      replay_binding_push(replay, &prefix);
    }
    Binding b = {.name = branch->args[0],
                 .value = first,
                 .object = true,
                 .next = replay->bindings};
    replay_binding_push(replay, &b);
    IrNode list = {.name = "[]",
                   .n = block.count ? block.count - 1 : 0,
                   .args = block.count ? block.binders + 1 : NULL};
    IrNode *quant_args[] = {&list, block.body};
    IrNode rest = {.name = exists ? "?" : "!", .n = 2, .args = quant_args};
    IrNode *type_ast = block.count > 1 ? &rest : block.body;
    IrNode *neg_args[] = {type_ast};
    IrNode negated = {.name = "~", .n = 1, .args = neg_args};
    if (type_ast && !exists)
      type_ast = &negated;
    Symbol type = type_ast ? replay_formula_type(replay, type_ast) : replay_fact_claim(t);
    Theorem result =
        replay_continuation(replay, branch->args[2], guard, depth, &t, &type, 1, type_ast);
    replay_binding_restore(replay, saved);
    free(block.binders);
    return result;
  }

  if (ir_is(head, "$nex", 0)) {
    replay_require(replay, !terms->n && proofs->n == 1, "negated existential signature");
    Theorem t = replay_expose_formula(replay, replay_eval(replay, proofs->args[0], guard, depth + 1));
    replay_require(replay, replay_negative_fact(t), "negated existential premise");
    Symbol q = get_thm(t)->y, body = fol_body(q, true),
           nb = unary(boolean.Not, body);
    Theorem double_not =
        proof_equation_symm(proof_instantiate(boolean.involution, body, Y));
    Theorem law = quant_all_definition(nb);
    law = proof_trans(
        law, proof_diagonal_congruence(
                 boolean.Not,
                 proof_diagonal_congruence(quantifiers.Exists, double_not)));
    t = replay_positive_meet(t);
    Theorem bridge = fol_equal(get_thm(t)->y, get_thm(law)->f);
    return meet_rewrite(t, proof_trans(bridge, proof_symm(law)));
  }
  if (ir_is(head, "$dne", 0)) {
    replay_require(replay, terms->n == 1 && proofs->n == 1, "double negation signature");
    return replay_change(replay, replay_eval(replay, proofs->args[0], guard, depth + 1),
                  replay_formula(replay, terms->args[0]));
  }
  if (ir_is(head, "$imp", 0) || ir_is(head, "$or", 0) ||
      ir_is(head, "$and", 0) || ir_is(head, "$nand", 0) ||
      ir_is(head, "$nor", 0) || ir_is(head, "$nimp", 0) ||
      ir_is(head, "$iff", 0) || ir_is(head, "$niff", 0)) {
    replay_require(replay, !terms->n && proofs->n >= 2, "Boolean expansion signature");
    Theorem known = replay_expose_formula(replay, replay_eval(replay, proofs->args[0], guard, depth + 1));
    ThmBody h;
    bool negative = head->name[1] == 'n';
    replay_require(replay, replay_negative_fact(known) == negative, "Boolean expansion polarity");
    replay_require(replay, replay_defined_head(replay, get_thm(known)->y, &h), "Boolean expansion operand");
    const char *kind = head->name + (negative ? 2 : 1);
    Symbol op = !strcmp(kind, "imp")   ? boolean.Impl
                : !strcmp(kind, "or")  ? boolean.Or
                : !strcmp(kind, "iff") ? prover_iff()
                                       : boolean.And;
    replay_require(replay, h.f == op, "Boolean expansion connective");
    Symbol a, b;
    bool disj, paired;
    replay_expansion_parts(op, negative, h.x, h.y, &a, &b, &disj, &paired, false);
    Symbol ta, tb;
    ThmBody type = h;
    IrNode *premise = proofs->args[0];
    if (ir_is(premise, "h", 1)) {
      Symbol raw = replay_binding(replay, premise, false)->value;
      ThmBody outer;
      if (negative && replay_defined_head(replay, raw, &outer) && outer.f == boolean.Not)
        raw = outer.x;
      ThmBody typed;
      if (replay_defined_head(replay, raw, &typed) && typed.f == op)
        type = typed;
    }
    replay_expansion_parts(op, negative, type.x, type.y, &ta, &tb, &disj, &paired,
                    true);
    ProofRecipe law = {.name = "FOF Boolean expansion",
                       .arity = 2,
                       .equation = true,
                       .parameter = 2 * op + negative,
                       .derive_for = replay_expansion_law};
    /* Negation simplification depends on the concrete operands. Derive this
     * schema with formal atoms even when the bounded recipe table is full;
     * expanding it directly at a compound operand can drop an advertised
     * atom (for example by cancelling a double negation). */
    proof_recipe_library_template(&law);
    Theorem equation = proof_recipe_apply(&law, h.x, h.y, Y);
    known = replay_positive_meet(known);
    if (get_thm(known)->y != get_thm(equation)->out)
      known =
          meet_rewrite(known, replay_equal(replay, get_thm(known)->y, get_thm(equation)->out));
    known = meet_rewrite(known, equation);
    return replay_expansion(replay, proofs, guard, depth, disj, paired, a, b, ta, tb, known);
  }
  if (ir_is(head, "$refl", 0)) {
    replay_require(replay, terms->n == 2 && !proofs->n && ir_is(terms->args[0], "$i", 0),
            "reflexivity signature");
    return replay_from_truth(replay,
        guard, proof_equation(eq_reflexive(replay_object(replay, terms->args[1], true))));
  }
  if (ir_is(head, "$sym", 0)) {
    replay_require(replay, terms->n == 3 && proofs->n == 1 && ir_is(terms->args[0], "$i", 0),
            "symmetry signature");
    Symbol a = replay_object(replay, terms->args[1], true), b = replay_object(replay, terms->args[2], true);
    return meet_rewrite(
        replay_change(replay, replay_eval(replay, proofs->args[0], guard, depth + 1), eq_value(a, b)),
        eq_symmetric_values(a, b));
  }
  if (ir_is(head, "$trivial", 0)) {
    replay_require(replay, !terms->n && !proofs->n, "truth signature");
    return replay_from_truth(replay, guard, proof_refl(boolean.True));
  }
  if (ir_is(head, "h", 1)) {

    Binding *b = replay_binding(replay, head, false);
    Theorem t = replay_expose_formula(replay, replay_weaken(replay, b->proof, guard));
    Decl *split = replay_split_reference(replay, b->annotation);
    if (split && (terms->n || proofs->n))
      return replay_apply_component(replay, t, split, terms, proofs, guard, depth);
    if (terms->n)
      t = replay_all_apply(replay, t, b->annotation, terms);
    if (!proofs->n)
      return t;
    ThmBody type;
    bool negative_type = replay_defined_head(replay, b->value, &type) && type.f == boolean.Not;
    if (proofs->n == 1 && !terms->n && (negative_type || replay_negative_fact(t))) {
      if (!negative_type)
        type.x = get_thm(t)->y;
      Symbol wanted = replay_canonical_type(replay, type.x);
      IrNode *argument = proofs->args[0];
      if (ir_is(argument, "lam", 3) && ir_is(argument->args[0], "h", 1) &&
          !ir_is(argument->args[1], "$inferred", 0)) {
        Symbol assumed_type=replay_formula_type(replay, argument->args[1]);
        if(replay_canonical_type(replay, assumed_type)==replay_neg(wanted)) {
          /* ~A applied to a proof of A by contradiction: the continuation
           * already has its ~A premise here. Reuse it rather than adding a
           * second mask, closing it to A, and contradicting ~A again. This
           * also handles ~~A applied to an A -> False continuation. */
          Theorem a=replay_change(replay, t,replay_neg(wanted));
          ++replay->reused_continuation_assumptions;
          return replay_continuation(replay, argument,guard,depth,&a,&assumed_type,1,NULL);
        }
        if(replay->use_split_model && guard==replay->C) {
          IrNode *annotation=b->annotation;bool negative=false;
          while(ir_is(annotation,"~",1)) {negative=!negative;annotation=annotation->args[0];}
          Decl *component=replay_split_reference(replay, annotation);
          if(component) {
            Symbol actual=replay_model_value(replay, component->component_value);
            Symbol target=negative?replay_neg(actual):replay_canonical_type(replay, actual);
            if(replay_canonical_type(replay, assumed_type)==target) {
              Theorem law=replay_model_fact(replay, replay_component_assumption_rule(replay, component,negative));
              Theorem a=replay_consume_assumption(replay, law,t);
              replay_require(replay, get_thm(a)->out==guard && get_thm(a)->x==guard && replay_fact_claim(a)==target,
                      "transported component assumption");
              ++replay->component_assumption_uses;
              return replay_continuation(replay, argument,guard,depth,&a,&assumed_type,1,NULL);
            }
          }
        }
      }
      ThmBody inner;
      if(negative_type && replay_defined_head(replay, type.x,&inner) && inner.f==boolean.Not &&
         ir_is(argument,"lam",3) && ir_is(argument->args[0],"h",1) &&
         (!replay->use_split_model || ir_is(argument->args[1],"$inferred",0))) {
        /* Preserve inferred/definitionally equal ~~A continuations. In a
         * changed AVATAR model an explicit unequal annotation needs the
         * component bridge in eval_expected below, not mere reassociation. */
        Theorem a=replay_change(replay, t,replay_canonical_type(replay, inner.x));
        Symbol assumed_type=inner.x;
        ++replay->reused_continuation_assumptions;
        return replay_continuation(replay, argument,guard,depth,&a,&assumed_type,1,NULL);
      }
      Theorem arg = replay_change(replay,
          replay_eval_expected(replay, proofs->args[0], guard, depth + 1, type.x), wanted);
      return replay_refute(replay, replay_change(replay, t, replay_neg(wanted)), arg);
    }
    for (size_t i = 0; i < proofs->n; ++i) {
      t = replay_expose_formula(replay, t);
      ThmBody h;
      replay_require(replay, !replay_negative_fact(t) && replay_defined_head(replay, get_thm(t)->y, &h) &&
                  h.f == boolean.Impl,
              "too many proof arguments");
      Theorem arg = replay_positive_meet(
          replay_change(replay, replay_eval_expected(replay, proofs->args[i], guard, depth + 1, h.x), h.x));
      t = replay_encode_meet(replay, meet_apply(t, arg));
    }
    return t;
  }
  replay_require(replay, head->n == 0, "step name expected");
  Step *s = replay_find_step(replay, head);
  if (s->formula) {
    Theorem t;
    if (s->binders && s->binders->n && !terms->n) {
      Symbol quantified =
          expected != UINT64_MAX ? expected : replay_formula(replay, s->formula);
      Symbol w = fol_witness(quantified, false),
             body = fol_body(quantified, false);
      t = replay_positive_meet(replay_instantiate_at(replay, s, w, guard));
      Symbol at = get_thm(fol_evaluate(w, body))->f;
      t = meet_rewrite(t, replay_formula_equal(replay, get_thm(t)->y, at));
      t = meet_all_intro(quantified, t);
    } else if (s->binders)
      t = replay_instantiate_signed(replay, s, terms, guard);
    else {
      t = replay_weaken(replay, s->fact, guard);
      if (terms->n)
        t = replay_all_apply(replay, t, s->formula, terms);
    }
    for (size_t i = 0; i < proofs->n; ++i) {
      t = replay_expose_formula(replay, t);
      ThmBody h;
      replay_require(replay, !replay_negative_fact(t) && replay_defined_head(replay, get_thm(t)->y, &h) &&
                  h.f == boolean.Impl,
              "formula proof application");
      Theorem a = replay_positive_meet(
          replay_change(replay, replay_eval_expected(replay, proofs->args[i], guard, depth + 1, h.x), h.x));
      t = replay_encode_meet(replay, meet_apply(t, a));
    }
    return t;
  }
  if (s->binders->n && !terms->n && !proofs->n) {
    replay_require(replay, expected != UINT64_MAX,
            "universally closed clause needs an expected formula");
    Symbol w = fol_witness(expected, false), body = fol_body(expected, false);
    Theorem t = replay_positive_meet(replay_instantiate_at(replay, s, w, guard));
    Symbol at = get_thm(fol_evaluate(w, body))->f;
    t = meet_rewrite(t, replay_formula_equal(replay, get_thm(t)->y, at));
    return meet_all_intro(expected, t);
  }
  replay_require(replay, proofs->n <= s->literals->n, "too many clause arguments");
  if (!s->guard && s->literals->n==1 && proofs->n==1 &&
      ir_is(proofs->args[0],"lam",3) && ir_is(proofs->args[0]->args[0],"h",1)) {
    replay_require(replay, terms->n==s->binders->n,"unit clause object arguments");
    Symbol *values=replay_allocate(replay, terms->n,sizeof(*values));
    for(size_t i=0;i<terms->n;++i) values[i]=replay_object(replay, terms->args[i],false);
    Theorem known=replay_instantiate_fact(replay, replay_clause_scope(replay, s,0),s->fact,NULL,replay_tuple(values,terms->n));
    free(values);
    /* Feed a proved unit directly to its refutation continuation. Keeping
     * the stronger premise also lets a later rewrite use its actual scope. */
    Symbol type=replay_fact_claim(known);
    return replay_continuation(replay, proofs->args[0],guard,depth,&known,&type,1,NULL);
  }
  if (s->guard && proofs->n == s->literals->n)
    return replay_apply_guarded_clause(replay, s, terms, proofs, guard, depth);
  if(!s->tree && !s->guard && !s->binders->n && !terms->n &&
     proofs->n==s->literals->n && s->literals->n)
    s->tree=replay_clause_tree(replay, replay_fact_claim(s->fact),s->literals->n);
  bool inherited=s->tree && !terms->n && proofs->n==s->literals->n;
  Theorem known = inherited ? replay_weaken(replay, s->fact,guard) : replay_instantiate_signed(replay, s, terms, guard);
  if (!s->literals->n)
    return known;
  ClauseTree *tree = inherited ? replay_keep_tree(replay, s->tree)
                              : replay_clause_tree(replay, replay_fact_claim(known), s->literals->n);
  if (proofs->n < s->literals->n) {
    Symbol *parts = replay_allocate(replay, s->literals->n, sizeof(*parts));
    size_t count = 0;
    replay_clause_literals(replay, tree, parts, &count, s->literals->n);
    replay_require(replay, count == s->literals->n, "clause literal count");
    Symbol cont = boolean.False;
    for (size_t i = count; i--;)
      cont = term(boolean.Impl, replay_neg(parts[i]), cont);
    free(parts);
    replay_free_tree(tree);
    Theorem t = replay_change(replay, known, cont);
    for (size_t i = 0; i < proofs->n; ++i) {
      ThmBody h;
      replay_require(replay, replay_defined_head(replay, get_thm(t)->y, &h) && h.f == boolean.Impl,
              "clause continuation");
      t = replay_encode_meet(replay, meet_apply(
          t, replay_positive_meet(replay_change(replay,
                 replay_eval_expected(replay, proofs->args[i], guard, depth + 1, h.x), h.x))));
    }
    return t;
  }
  Theorem *args = replay_allocate(replay, proofs->n, sizeof(*args));
  for (size_t i = 0; i < proofs->n; ++i)
    args[i] = replay_eval(replay, proofs->args[i], guard, depth + 1);
  size_t count = 0;
  Theorem excluded = replay_refute_clause(replay, tree, args, &count, proofs->n);
  replay_require(replay, count == proofs->n, "clause argument count");
  Theorem result = replay_refute(replay, known, excluded);
  free(args);
  replay_free_tree(tree);
  return result;
}
Theorem replay_eval(Replay *replay, IrNode *n, Symbol guard, unsigned depth) {
  return replay_eval_expected(replay, n, guard, depth, UINT64_MAX);
}
/* Select one immutable model substitution on entering an AVATAR conflict.
 * The fresh extra slot remains free while its first-order proof is replayed.
 * No rewrite or ordinary clause application changes the interpretation. */
static Theorem replay_branch_fact(Replay *replay, Theorem t,Symbol data) {
  replay_require(replay, replay->model_substitution && data==replay->model_data,"active model fact substitution");
  return model_substitution_fact(replay->model_substitution,t);
}
static bool replay_conflict_boundary(Replay *replay, IrNode *literals,Step *step) {
  if(replay->model_data || !literals->n || !step->propositional)return false;
  Dependencies *d=replay->dependencies+replay->current_record;
  for(size_t i=0;i<d->count;++i) {
    size_t k=replay->step_index[d->ids[i]];
    if(k!=SIZE_MAX && !replay->steps[k].propositional)return true;
  }
  return false;
}
static bool replay_enters_branch(Replay *replay, IrNode *literals,Step *step) {
  return replay->use_split_model && replay->restrict_avatar && replay_conflict_boundary(replay, literals,step) &&
         (!replay->automatic_avatar || replay->avatar_schedule.records[replay->current_record].guard);
}
/* Guards sort and deduplicate their literals; locate a member without
 * rescanning the entire conflict for every source literal. */
static size_t replay_split_member_index(Replay *replay, SplitGuard *guard,Symbol value) {
  size_t first=0,last=split_guard_size(guard);
  while(first<last) {
    size_t middle=first+(last-first)/2;
    if(split_guard_literal(guard,middle)<value)first=middle+1;
    else last=middle;
  }
  replay_require(replay, first<split_guard_size(guard) && split_guard_literal(guard,first)==value,
          "AVATAR branch member");
  return first;
}
/* Turn a refuted conjunction of split assumptions back into a SAT clause.
 * Use checked signed splitting and conjunction introduction, keeping every
 * component opaque. Generic formula equality would expand and repeatedly
 * compare the entire wide conflict. */
static Theorem replay_discharge_split_conflict(Replay *replay, Theorem excluded,SplitGuard *guard,
                                        Symbol value,size_t count) {
  if(count==1)return replay_change(replay, excluded,value);
  ClauseTree *tree=replay_clause_tree(replay, value,count);
  Theorem mask=proof_app(signed_filter(!tree->negative),replay->C,tree->atom);
  Theorem *args=replay_allocate(replay, count,sizeof(*args));
  Theorem *members=replay_allocate(replay, split_guard_size(guard),sizeof(*members));
  size_t at=0;replay_split_clause(replay, tree,signed_block(mask),args,&at,count);
  replay_require(replay, at==count,"AVATAR conflict leaves");
  for(size_t i=0;i<count;++i)
    members[replay_split_member_index(replay, guard,replay_fact_claim(args[i]))]=replay_positive_meet(args[i]);
  Theorem base=signed_weaken(split_guard_base(replay->base_guard),mask);
  Theorem all=split_guard_conjoin(guard,base,members);
  ThmBody shape=*get_thm(split_guard_mask(guard));
  Theorem restriction=meet_chain(all,meet_projection(replay->C,shape.y,true));
  Theorem zero=replay_zero_of(replay, replay_refute(replay, signed_weaken(replay_encode_meet(replay, excluded),mask),restriction));
  zero=proof_as_application(proof_trans(zero,proof_equation(mask)),
                              signed_filter(!tree->negative),replay->C,tree->atom);
  Theorem result=signed_finish(replay->C,tree->atom,tree->negative,zero);
  free(members);free(args);replay_free_tree(tree);return result;
}
/* A branch model has condition base & round(restriction & extra). Prepare
 * its restriction support once, then consume the proved rounding equation
 * of each concrete restriction during instantiation. */
static Theorem replay_branch_support_law(Symbol base,Symbol restriction,Symbol extra) {
  Symbol condition=term(boolean.And,base,ite_round(term(boolean.And,restriction,extra)));
  Theorem included=logic_and_right(logic_assume(condition));
  included=logic_rewrite(included,ite_round_boolean(boolean.And,restriction,extra));
  included=meet_from_implication(logic_and_left(included));
  Theorem self=proof_as_application(proof_symm(bool_and_idempotent(condition)),boolean.And,condition,condition);
  return meet_rewrite(self,proof_equation(included));
}
static Theorem replay_prove_avatar_branch(Replay *replay, IrNode *p,IrNode *literals,Symbol value) {
  uint64_t start=record_proof_input_steps();
  Symbol *members=replay_allocate(replay, literals->n,sizeof(*members));
  for(size_t i=0;i<literals->n;++i)members[i]=replay_neg(replay_formula(replay, literals->args[i]));
  SplitGuard *outer=split_guard_intern(replay->split_guards,members,literals->n);
  ThmBody outer_mask=*get_thm(split_guard_mask(outer));
  Symbol restriction=outer_mask.y,original_C=replay->C,base=get_thm(theory_node(replay->C).definition)->x;
  Symbol extra=unary(boolean.P1,unary(boolean.P0,Y));
  Symbol data=model_update(term(boolean.And,restriction,extra),Y);
  SplitGuards *saved_guards=replay->split_guards;
  SplitGuard *saved_base=replay->base_guard,*saved_active=replay->active_split_guard;
  ExtraModel *saved_model=replay->extra_model;
  MaskFrame *saved_masks=replay->masks;
  Binding *saved_bindings=replay->bindings;
  replay->model_data=data;
  replay->model_substitution=model_substitution_begin(data);
  replay->C=get_thm(model_substitution_term(replay->model_substitution,original_C))->out;
  replay->extra_model=extra_model_begin(replay->C,data,replay_callback_expand_operator,fol_equal,replay_callback_operator_congruence);
  replay_clear_normalization(replay);
  replay->split_guards=split_guards_with_base(saved_guards,replay->C);
  replay->base_guard=split_guard_intern(replay->split_guards,NULL,0);
  replay->active_split_guard=split_guard_intern(replay->split_guards,members,literals->n);
  Theorem rm=extra_model_round(replay->extra_model,restriction);
  Theorem rounded=proof_as_application(rm,conditional.Ite,restriction,term(boolean.Pair,boolean.True,boolean.False));
  static const ProofRecipe support={.name="TPTP branch restriction support.v1",.arity=3,.derive=replay_branch_support_law};
  Symbol support_args[]={base,restriction,extra};
  replay->branch_support=theory_retain(proof_recipe_apply_facts(&support,support_args,1,&rounded));

  replay_require(replay, get_thm(replay->branch_support)->y==split_guard_value(replay->active_split_guard),"branch restriction evidence");
  Dependencies *deps = replay->dependencies + replay->current_record;
  /* Dependency IDs are unique. Temporarily replace only the facts consumed
   * by this conflict, rather than copying/scanning every preceding step. */
  typedef struct {
    size_t index;
    Step previous;
  } ImportedStep;
  ImportedStep *imported = replay_allocate(replay, deps->count, sizeof(*imported));
  size_t imported_count = 0;
  for(size_t j=0;j<deps->count;++j) {
    size_t i=replay->step_index[deps->ids[j]];
    if (i == SIZE_MAX)
      continue;
    ImportedStep *saved = imported + imported_count++;
    *saved = (ImportedStep){i, replay->steps[i]};
    Step *s = replay->steps + i, *old = &saved->previous;
    replay_require(replay, old->fact!=0,"live branch dependency");
    s->full_fact = 0;
    s->tree = NULL; /* Imported facts use the branch's model, not its tree. */
    s->unit_rule[0]=s->unit_rule[1]=0;
    s->unit_instance[0]=s->unit_instance[1]=NULL;
    s->clause_instance[0]=s->clause_instance[1]=NULL;
    s->unit_prefix[0]=s->unit_prefix[1]=NULL;
    if(old->guard && split_guard_size(old->guard))
      model_substitution_define(replay->model_substitution,split_guard_mask(old->guard));
    s->fact=theory_retain(replay_branch_fact(replay, old->fact,data));
    if(old->guard) {
      size_t n=split_guard_size(old->guard);Symbol *a=replay_allocate(replay, n,sizeof(*a));
      for(size_t k=0;k<n;++k)a[k]=split_guard_literal(old->guard,k);
      s->guard=split_guard_intern(replay->split_guards,a,n);free(a);
      s->full_value=get_thm(model_substitution_term(replay->model_substitution,old->full_value))->out;
    }
    Symbol mask=s->guard?split_guard_value(s->guard):replay->C;
    replay_require(replay, get_thm(s->fact)->x==mask,"imported fact has canonical model guard");
  }
  replay->branch_entries++;replay->branch_entry_steps+=record_proof_input_steps()-start;
  replay->masks=NULL;
  Binding *local=replay_allocate(replay, literals->n,sizeof(*local));
  for(size_t i=0;i<literals->n;++i) {
    replay_require(replay, ir_is(p,"lam",3)&&ir_is(p->args[0],"h",1),"AVATAR branch literal lambda");
    size_t k=replay_split_member_index(replay, replay->active_split_guard,members[i]);
    Theorem fact=meet_chain(replay->branch_support,split_guard_member(replay->active_split_guard,k));
    local[i]=(Binding){.name=p->args[0],.annotation=p->args[1],.value=replay_formula_type(replay, p->args[1]),
                       .proof=replay_change(replay, fact,replay_formula(replay, p->args[1])),.next=replay->bindings};
    replay_binding_push(replay, local+i);p=p->args[2];
  }
  Theorem contradiction=replay_change(replay, replay_eval(replay, p,replay->C,0),boolean.False);
  start=record_proof_input_steps();
  /* This is the only exit: specialize the remaining free extra slot to true
   * after obtaining a contradiction, and recover a baseline SAT conflict. */
  Theorem result=proof_symm(proof_trans(proof_equation(contradiction),bool_and_false(replay->C)));
  result=model_substitution_equation(model_baseline_substitution(),result);
  Theorem identity=proof_equation_symm(proof_instantiate(boolean.identity,restriction,Y));
  Theorem clean=ite_rewrite(identity,proof_refl(boolean.True),proof_refl(boolean.False));
  clean=proof_trans(clean,proof_symm(rm));
  clean=proof_congruence(boolean.And,proof_refl(base),clean);
  result=proof_trans(result,clean);
  result=proof_as_application(result,boolean.And,base,restriction);
  result=replay_positive_meet(signed_finish(base,restriction,true,result));
  ThmBody original=*get_thm(theory_node(original_C).definition);
  result=meet_chain(meet_projection(original.x,original.y,false),result);
  replay->branch_exit_steps+=record_proof_input_steps()-start;
  replay_binding_restore(replay, saved_bindings);free(local);free(members);
  for (size_t i = 0; i < imported_count; ++i) {
    Step *s = replay->steps + imported[i].index;
    replay_release_step(s);
    *s = imported[i].previous;
  }
  free(imported);
  theory_release(replay->branch_support);replay->branch_support=0;
  ExtraModelStats ms=extra_model_stats(replay->extra_model);
  replay->branch_model_stats.agreements+=ms.agreements;replay->branch_model_stats.agreement_hits+=ms.agreement_hits;
  replay->branch_model_stats.units+=ms.units;replay->branch_model_stats.hits+=ms.hits;
  replay->branch_model_stats.preparation+=ms.preparation;replay->branch_model_stats.applications+=ms.applications;
  replay->branch_model_stats.parameters+=ms.parameters;
  replay->branch_model_stats.parameter_nodes+=ms.parameter_nodes;
  replay->branch_model_stats.parameter_hits+=ms.parameter_hits;
  replay->branch_model_stats.parameter_setup+=ms.parameter_setup;
  replay->branch_model_stats.parameter_transport+=ms.parameter_transport;
  extra_model_end(replay->extra_model);replay->extra_model=saved_model;
  split_guards_end(replay->split_guards);replay->split_guards=saved_guards;
  replay->base_guard=saved_base;replay->active_split_guard=saved_active;
  ModelSubstitutionStats ss=model_substitution_stats(replay->model_substitution);
  replay->model_stats.terms+=ss.terms;replay->model_stats.facts+=ss.facts;
  replay->model_stats.hits+=ss.hits;replay->model_stats.steps+=ss.steps;
  model_substitution_end(replay->model_substitution);replay->model_substitution=NULL;
  replay->C=original_C;replay->model_data=0;replay->masks=saved_masks;
  replay_clear_normalization(replay);
  start=record_proof_input_steps();
  result=replay_discharge_split_conflict(replay, result,outer,value,literals->n);
  replay->branch_exit_steps+=record_proof_input_steps()-start;
  return result;
}
Symbol replay_tree_value(ClauseTree *t) {
  return t->negative ? replay_neg(t->atom) : t->atom;
}
static ClauseTree *replay_delete_clause_leaf(Replay *replay, ClauseTree *t,size_t at) {
  replay_require(replay, at<t->count,"clause deletion position");
  if(!t->left)return NULL;
  bool right=at>=t->left->count;
  ClauseTree *child=right?t->right:t->left, *sibling=right?t->left:t->right;
  ClauseTree *changed=replay_delete_clause_leaf(replay, child,right?at-t->left->count:at);
  if(!changed)return replay_keep_tree(replay, sibling);
  ClauseTree *r=replay_allocate(replay, 1,sizeof(*r));
  r->references=1;r->count=t->count-1;
  r->left=right?replay_keep_tree(replay, sibling):changed;
  r->right=right?changed:replay_keep_tree(replay, sibling);
  r->atom=term(boolean.Or,replay_tree_value(r->left),replay_tree_value(r->right));
  r->signs=r->left->negative+2*r->right->negative;
  Theorem shape=proof_as_application(proof_refl(r->atom),boolean.Or,
                                      replay_tree_value(r->left),replay_tree_value(r->right));
  r->shape=theory_retain(signed_import(r->signs,shape,r->left->atom,r->right->atom));
  return r;
}
/* From the excluded reduced clause and excluded pivot, exclude the old
 * clause. Unchanged subtrees are single signed facts, not lists of leaves. */
static Theorem replay_exclude_deleted(Replay *replay, ClauseTree *old,ClauseTree *reduced,size_t at,
                               Theorem excluded,Theorem pivot) {
  if(!old->left)return pivot;
  ++replay->clause_path_nodes;
  bool right=at>=old->left->count;
  ClauseTree *child=right?old->right:old->left;
  Theorem children[2];
  if(child->count==1) {
    children[right]=pivot;
    children[!right]=excluded;
  } else {
    replay_require(replay, reduced && reduced->left,"reduced clause branch");
    signed_split(reduced->signs,reduced->shape,excluded,&reduced->packing,children);
    children[right]=replay_exclude_deleted(replay, child,right?reduced->right:reduced->left,
        right?at-old->left->count:at,children[right],pivot);
  }
  return signed_join(old->signs,old->shape,children[0],children[1],&old->packing);
}
static int replay_compare_ir_ids(const void *a,const void *b) {
  const IrNode *x=*(IrNode *const *)a,*y=*(IrNode *const *)b;
  return (x->id>y->id)-(x->id<y->id);
}
/* Recognize a closed unit continuation. Both inner hypotheses are bound
 * here, so it can be checked under C without the result-clause hypotheses.
 * Its actual annotations and contradiction are still checked by eval. */
static bool replay_closed_unit_continuation(Replay *replay, IrNode *p) {
  if(!ir_is(p,"lam",3) || !ir_is(p->args[0],"h",1))return false;
  IrNode *a=p->args[2];
  if(!ir_is(a,"app",3) || a->args[0]->n || !ir_is(a->args[1],"[]",0) ||
     strcmp(a->args[2]->name,"[]") || a->args[2]->n!=1)return false;
  size_t k=replay->step_index[a->args[0]->id];
  if(k==SIZE_MAX)return false;
  Step *s=replay->steps+k;
  if(!s->fact || s->formula || s->guard || s->binders->n || s->literals->n!=1)return false;
  IrNode *b=a->args[2]->args[0];
  if(!ir_is(b,"lam",3) || !ir_is(b->args[0],"h",1) || b->args[0]==p->args[0])return false;
  IrNode *end=b->args[2];
  if(!ir_is(end,"app",3) || !ir_is(end->args[1],"[]",0) ||
     strcmp(end->args[2]->name,"[]") || end->args[2]->n!=1)return false;
  return (end->args[0]==b->args[0] && end->args[2]->args[0]==p->args[0]) ||
         (end->args[0]==p->args[0] && end->args[2]->args[0]==b->args[0]);
}
Theorem replay_incremental_clause(Replay *replay, IrNode *p,IrNode *literals,Step *pending) {
  if(!literals->n || replay->split_count)return 0;
  IrNode **names=replay_allocate(replay, literals->n,sizeof(*names)), *body=p;
  bool supported=true;
  for(size_t i=0;i<literals->n;++i) {
    if(!ir_is(body,"lam",3) || !ir_is(body->args[0],"h",1) ||
       !ir_is(body->args[1],"~",1) || body->args[1]->args[0]!=literals->args[i]) {
      supported=false;break;
    }
    names[i]=body->args[0];body=body->args[2];
  }
  if(!supported || !ir_is(body,"app",3) || body->args[0]->n ||
     !ir_is(body->args[1],"[]",0) || strcmp(body->args[2]->name,"[]")) {
    free(names);return 0;
  }
  size_t k=replay->step_index[body->args[0]->id];
  Step *source=k==SIZE_MAX?NULL:replay->steps+k;
  if(!source || !source->fact || source->formula || source->guard || source->binders->n ||
     source->literals->n!=literals->n+1 || body->args[2]->n!=source->literals->n) {
    free(names);return 0;
  }
  IrNode *args=body->args[2];size_t pivot=SIZE_MAX,next=0;
  for(size_t i=0;i<args->n;++i) {
    if(next<literals->n && args->args[i]==names[next] &&
       source->literals->args[i]==literals->args[next])++next;
    else if(pivot==SIZE_MAX && replay_closed_unit_continuation(replay, args->args[i]))pivot=i;
    else {supported=false;break;}
  }
  /* Repeated names would capture earlier result hypotheses. */
  qsort(names,literals->n,sizeof(*names),replay_compare_ir_ids);
  for(size_t i=1;i<literals->n;++i)if(names[i]==names[i-1])supported=false;
  free(names);
  if(!supported || next!=literals->n || pivot==SIZE_MAX)return 0;
  Theorem unit=replay_eval(replay, args->args[pivot],replay->C,0);
  if(!source->tree)source->tree=replay_clause_tree(replay, replay_fact_claim(source->fact),source->literals->n);
  ClauseTree *tree=source->tree,*leaf=tree;size_t position=pivot;
  while(leaf->left) {
    if(position<leaf->left->count)leaf=leaf->left;
    else {position-=leaf->left->count;leaf=leaf->right;}
  }
  unit=replay_change(replay, unit,leaf->negative?leaf->atom:replay_neg(leaf->atom));
  ClauseTree *reduced=replay_delete_clause_leaf(replay, tree,pivot);
  Theorem mask=proof_app(signed_filter(!reduced->negative),replay->C,reduced->atom);
  Theorem excluded=replay_exclude_deleted(replay, tree,reduced,pivot,signed_block(mask),signed_weaken(unit,mask));
  Theorem zero=replay_zero_of(replay, replay_refute(replay, signed_weaken(source->fact,mask),excluded));
  zero=proof_as_application(proof_trans(zero,proof_equation(mask)),
                             signed_filter(!reduced->negative),replay->C,reduced->atom);
  Theorem result=signed_finish(replay->C,reduced->atom,reduced->negative,zero);
  pending->tree=reduced;++replay->clause_path_records;
  return result;
}
static size_t replay_exclusion_index(Replay *replay, ClauseExclusions *view,ClauseTree *tree,size_t parent) {
  size_t i=view->count++;
  view->nodes[i]=(ExcludedBranch){.tree=tree,.parent=parent};
  replay_walk_entry(replay, &view->index,replay_tree_value(tree))->value=i+1;
  if(tree->left) {
    view->nodes[i].left=replay_exclusion_index(replay, view,tree->left,i);
    view->nodes[i].right=replay_exclusion_index(replay, view,tree->right,i);
  }
  return i;
}
static Theorem replay_exclusion_at(ClauseExclusions *view,size_t i) {
  ExcludedBranch *node=view->nodes+i;
  if(!node->excluded) {
    Theorem parent=replay_exclusion_at(view,node->parent);
    ExcludedBranch *p=view->nodes+node->parent;Theorem children[2];
    signed_split(p->tree->signs,p->tree->shape,parent,&p->tree->packing,children);
    view->nodes[p->left].excluded=children[0];view->nodes[p->right].excluded=children[1];
  }
  return node->excluded;
}
static Theorem replay_exclusion_regroup(Replay *replay, ClauseTree *tree,ClauseExclusions *view) {
  size_t found=replay_walk_entry(replay, &view->index,replay_tree_value(tree))->value;
  if(found) {
    if(tree->left)++replay->regrouped_shared_branches;
    return replay_exclusion_at(view,found-1);
  }
  replay_require(replay, tree->left!=NULL,"regrouped clause leaf");
  Theorem left=replay_exclusion_regroup(replay, tree->left,view),right=replay_exclusion_regroup(replay, tree->right,view);
  return signed_join(tree->signs,tree->shape,left,right,&tree->packing);
}
/* Factoring/permutation is a relabeling of clause continuations. Preserve
 * common subtrees and demand only the target exclusions actually needed by
 * the source. In particular, duplicate source leaves reuse one exclusion. */
static Theorem replay_regroup_clause(Replay *replay, IrNode *p,IrNode *literals,Symbol value) {
  if(!literals->n)return 0;
  WalkMemo names={0};IrNode *body=p;bool supported=true;
  for(size_t i=0;i<literals->n;++i) {
    if(!ir_is(body,"lam",3) || !ir_is(body->args[0],"h",1) ||
       !ir_is(body->args[1],"~",1) || body->args[1]->args[0]!=literals->args[i] ||
       replay_walk_entry(replay, &names,body->args[0]->id)->value) {supported=false;break;}
    replay_walk_entry(replay, &names,body->args[0]->id)->value=i+1;body=body->args[2];
  }
  if(!supported || !ir_is(body,"app",3) || body->args[0]->n ||
     strcmp(body->args[1]->name,"[]") || strcmp(body->args[2]->name,"[]")) {free(names.entries);return 0;}
  size_t k=replay->step_index[body->args[0]->id];Step *s=k==SIZE_MAX?NULL:replay->steps+k;
  IrNode *args=body->args[2];
  if(!s || !s->fact || s->formula || s->guard || !args->n || s->literals->n!=args->n ||
     s->binders->n!=body->args[1]->n) {free(names.entries);return 0;}
  size_t *mapping=replay_allocate(replay, args->n,sizeof(*mapping));
  for(size_t i=0;i<args->n;++i) {
    mapping[i]=replay_walk_entry(replay, &names,args->args[i]->id)->value;
    if(!mapping[i])supported=false;
  }
  free(names.entries);
  if(!supported){free(mapping);return 0;}
  Theorem known=s->binders->n?replay_instantiate_signed(replay, s,body->args[1],replay->C):s->fact;
  ClauseTree *instance=s->binders->n?replay_clause_tree(replay, replay_fact_claim(known),args->n):NULL;
  if(!instance && !s->tree)s->tree=replay_clause_tree(replay, replay_fact_claim(s->fact),args->n);
  ClauseTree *source=instance?instance:s->tree;
  Symbol *leaves=replay_allocate(replay, args->n,sizeof(*leaves));size_t count=0;
  replay_clause_literals(replay, source,leaves,&count,args->n);
  for(size_t i=0;i<args->n;++i)
    if(leaves[i]!=replay_formula(replay, literals->args[mapping[i]-1]))supported=false;
  free(leaves);free(mapping);
  if(!supported){replay_free_tree(instance);return 0;}
  if(replay_fact_claim(known)==value) {
    replay_free_tree(instance);++replay->regrouped_clauses;return known;
  }
  ClauseTree *target=replay_clause_tree(replay, value,literals->n);
  ClauseExclusions view={.nodes=replay_allocate(replay, 2*literals->n-1,sizeof(*view.nodes))};
  replay_exclusion_index(replay, &view,target,SIZE_MAX);
  Theorem mask=proof_app(signed_filter(!target->negative),replay->C,target->atom);
  view.nodes[0].excluded=signed_block(mask);
  Theorem excluded=replay_exclusion_regroup(replay, source,&view);
  Theorem zero=replay_zero_of(replay, replay_refute(replay, signed_weaken(known,mask),excluded));
  zero=proof_as_application(proof_trans(zero,proof_equation(mask)),signed_filter(!target->negative),replay->C,target->atom);
  Theorem result=signed_finish(replay->C,target->atom,target->negative,zero);
  free(view.nodes);free(view.index.entries);replay_free_tree(target);replay_free_tree(instance);
  ++replay->regrouped_clauses;return result;
}

static Theorem replay_prove_signed_clause_impl(Replay *replay, IrNode *p, IrNode *literals, Symbol value,
                                    Step *step) {
  if(replay_enters_branch(replay, literals,step))return replay_prove_avatar_branch(replay, p,literals,value);
  if(!step->guard) {
    Theorem regrouped=replay_regroup_clause(replay, p,literals,value);
    if(regrouped)return regrouped;
  }
  if(literals->n==1 && !step->guard) {
    Theorem unit=replay_direct_clause_unit(replay, p,replay->C,0);
    if(unit)return replay_change(replay, unit,value);
  }
  SplitGuard *sg = step->guard;
  Symbol base = sg ? split_guard_value(sg) : replay->C;
  size_t plain_count = sg ? step->plain_count : literals->n;
  if (!literals->n)
    return replay_change(replay, replay_eval(replay, p, base, 0), boolean.False);
  IrNode *body = p;
  for (size_t i = 0; i < literals->n; ++i) {
    if (!ir_is(body, "lam", 3)) {
      Theorem known = replay_eval(replay, p, base, 0);
      if (!sg) return replay_change(replay, known, value);
      known = replay_positive_meet(replay_change(replay, known, step->full_value));
      Symbol *as = replay_allocate(replay, literals->n + 1, sizeof(*as));
      as[0] = replay->C;
      for (size_t j = 0; j < literals->n; ++j) {
        bool negative;
        replay_literal_parts(replay, replay_formula(replay, literals->args[j]), as + j + 1, &negative);
      }
      Theorem reduced = boolean_equation(
          term(boolean.And, base, step->full_value), term(boolean.And, base, value),
          literals->n + 1, as);
      free(as);
      return replay_encode_meet(replay, proof_as_application(
          proof_trans(proof_equation(known), reduced), boolean.And, base, value));
    }
    body = body->args[2];
  }
  ClauseTree *tree = replay_clause_tree(replay, value, plain_count);
  Theorem mask = proof_app(signed_filter(!tree->negative), base, tree->atom);
  Symbol g = get_thm(mask)->out;
  MaskFrame frame = {.value=g, .parent=base, .definition=mask, .outer=replay->masks};
  replay_mask_push(replay, &frame);
  Theorem *arguments = replay_allocate(replay, plain_count, sizeof(*arguments));
  size_t count = 0, plain_at = 0;
  replay_split_clause(replay, tree, signed_block(mask), arguments, &count, plain_count);
  replay_require(replay, count == plain_count, "clause hypothesis count");
  Binding *saved = replay->bindings, *local = replay_allocate(replay, literals->n, sizeof(*local));
  for (size_t i = 0; i < literals->n; ++i) {
    replay_require(replay, ir_is(p, "lam", 3) && ir_is(p->args[0], "h", 1),
            "clause literal lambda");
    Symbol annotation = replay_formula(replay, p->args[1]);
    Theorem argument = sg && step->activation[i] != SIZE_MAX
        ? replay_weaken(replay, split_guard_member(sg, step->activation[i]), g)
        : arguments[plain_at++];
    local[i] = (Binding){.name = p->args[0],
                         .annotation = p->args[1],
                         .value = replay_formula_type(replay, p->args[1]),
                         .proof = replay_change(replay, argument, annotation),
                         .next = replay->bindings};
    replay_binding_push(replay, local + i);
    p = p->args[2];
  }
  Theorem zero = replay_zero_of(replay, replay_eval(replay, p, g, 0));
  replay_binding_restore(replay, saved);
  replay_mask_pop(replay, &frame);
  zero = proof_as_application(proof_trans(zero, proof_equation(mask)),
                              signed_filter(!tree->negative), base, tree->atom);
  Theorem result = signed_finish(base, tree->atom, tree->negative, zero);
  free(arguments);
  free(local);
  replay_free_tree(tree);
  return result;
}
Theorem replay_prove_signed_clause(Replay *replay, IrNode *p,IrNode *literals,Symbol value,Step *step) {
  bool boundary=replay_conflict_boundary(replay, literals,step),strong=replay_enters_branch(replay, literals,step);
  uint64_t start=record_proof_input_steps(),entry=replay->branch_entry_steps,exit=replay->branch_exit_steps;
  Theorem result=replay_prove_signed_clause_impl(replay, p,literals,value,step);
  if(replay->show_costs && boundary) {
    AvatarConflict *plan=replay->avatar_schedule.records+replay->current_record;
    fprintf(stderr,"  AVATAR conflict %s: %s; %llu steps (entry %llu, discharge %llu); "
      "estimate %llu saved / %llu boundary, %llu rewrites / %llu transport nodes\n",
      replay->current_step,strong?"guard":"clause",(unsigned long long)(record_proof_input_steps()-start),
      (unsigned long long)(replay->branch_entry_steps-entry),(unsigned long long)(replay->branch_exit_steps-exit),
      (unsigned long long)plan->saving,(unsigned long long)plan->boundary,
      (unsigned long long)plan->rewrites,(unsigned long long)plan->operations);
  }
  return result;
}
