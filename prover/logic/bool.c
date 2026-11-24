#include "prover/core/library.h"
#include "prover/core/profile.h"
#include <inttypes.h>
#include <stdio.h>
#include "prover/logic/bool.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/constants.h"

static Theorem identity_at(Symbol s, Theorem scratch) {
  Theorem identity=proof_cache_identity(s);
  if (identity) return identity;
  theory_require(rule_refl(s,scratch),"identity");
  return scratch;
}

void subst_const(Theorem laws, Symbol u, Symbol v, Theorem dest, Theorem scratch) {
  if (u==X || u==Y) {
    theory_require(rule_proj1(u,v,scratch) &&
      rule_substitute2(laws,scratch,scratch,laws+(u==Y),dest),"constant fixed first argument");
    return;
  }
  if (v==X || v==Y) {
    theory_require(rule_proj2(u,v,scratch) &&
      rule_substitute2(laws+1,scratch,scratch,laws+(v==Y),dest),"constant fixed second argument");
    return;
  }
  if (u==v) {
    theory_require(rule_proj2(u,X,scratch) &&
      rule_substitute2(laws+1,scratch,scratch,laws,scratch+1) &&
      rule_proj1(u,X,scratch) &&
      rule_substitute1(laws,scratch,scratch,scratch+1,dest),"constant repeated argument");
    return;
  }
  theory_require(rule_proj1(X, v, scratch), "constant projection X");
  theory_require(rule_substitute2(laws, scratch, scratch, laws, scratch + 1),
                "constant first argument");
  theory_require(rule_proj2(X, v, scratch), "constant projection Y");
  theory_require(rule_substitute1(laws + 1, scratch, scratch, scratch + 1, scratch + 1),
                "constant diagonal");
  theory_require(rule_proj2(u, v, scratch), "constant substitution projection");
  theory_require(rule_substitute2(laws + 1, scratch, scratch, scratch + 1, dest),
                "constant substitution");
}

void eq_unfold(Theorem eq, Theorem unfold, Theorem dest, Theorem scratch) {
  ThmBody b = *get_thm(unfold);
  Theorem x=identity_at(b.x,scratch), y=b.x==b.y ? x : identity_at(b.y,scratch+1);
  theory_require(rule_substitute1(unfold, x, y, eq, dest), "unfold");
}

void unique_out(Theorem first, Theorem second, Theorem dest, Theorem scratch) {
  ThmBody b = *get_thm(second);
  Theorem x=identity_at(b.x,scratch), y=b.x==b.y ? x : identity_at(b.y,scratch+1);
  theory_require(rule_substitute2(second, x, y, first, dest),
                "unique output");
}

void eq_symm(Theorem eq, Theorem dest, Theorem scratch) {
  ThmBody b = *get_thm(eq);
  theory_require(b.x == X && b.y == Y, "symmetry requires an equality");
  Theorem identity=identity_at(b.f,scratch);
  unique_out(identity, eq, dest, scratch + 1);
}

PROFILE_PROOF(proof_refl, (Symbol s), (s)) {
  Theorem shared=proof_share_get((ThmBody){s,s,X,Y});
  if (shared) return shared;
  Theorem cached=proof_cache_identity(s);
  if (cached) return cached;
  ScratchMark mark = theory_scratch_mark();
  Theorem t = theory_scratch_reserve(1);
  theory_require(rule_refl(s, t), "reflexivity");
  proof_share_save(t);
  return theory_scratch_return(mark, t);
}

/* Constant substitution through the ordinary application interface lets a
 * derivation share projections and diagonal instances as well as its final
 * application. The fixed-destination subst_const remains for legacy callers. */
static Theorem constant_application(Symbol f, Symbol x, Symbol y, ProofApplication apply, void *data) {
  Theorem laws=theory_node(f).constant, p, value;
  bool diagonal=false;
  if (x==X || x==Y) {
    p=apply(data,X,x,y); value=laws+(x==Y);
  } else if (y==X || y==Y) {
    ++laws; p=apply(data,Y,x,y); value=theory_node(f).constant+(y==Y);
  } else if (x==y) {
    value=apply(data,f,x,X); p=apply(data,X,x,X); diagonal=true;
  } else {
    ++laws; value=apply(data,f,y,y); p=apply(data,Y,x,y);
  }
  Theorem result=theory_scratch_reserve(1);
  theory_require(diagonal ? rule_substitute1(laws,p,p,value,result) :
                           rule_substitute2(laws,p,p,value,result),"shared constant application");
  return result;
}

static Theorem application_body(Symbol f, Symbol x, Symbol y, ProofApplication apply, void *data) {
  theory_require(apply!=NULL,"application callback");
  theory_require(f < theory_symbol_count() && x < theory_symbol_count() && y < theory_symbol_count(),
                "application symbols");
  /* This also covers X(X,Y) and Y(X,Y), using the stable cached identities
   * when present instead of emitting the identical projection again. */
  if (x == X && y == Y) return proof_refl(f);
  if (f == X || f == Y) {
    Theorem t = theory_scratch_reserve(1);
    theory_require(f == X ? rule_proj1(x, y, t) : rule_proj2(x, y, t), "projection");
    return t;
  }
  if (theory_node(f).constant) {
    Theorem law = theory_node(f).constant;
    if (x == X && y == X) return law;
    if (x == Y && y == Y) return law + 1;
    return constant_application(f,x,y,apply,data);
  }
  if (theory_node(f).unary) {
    Theorem law = theory_node(f).unary;
    if (x == X && y == X) return law;
    if (x != y) {
      Theorem diagonal = apply(data, f, x, x);
      Theorem p = apply(data, X, x, y);
      Theorem t = theory_scratch_reserve(1);
      theory_require(rule_substitute2(law, p, p, diagonal, t), "unary substitution");
      return t;
    }
    if ((f == boolean.P0 || f == boolean.P1) &&
        (x == boolean.Pair || theory_node(x).definition)) {
      Theorem pair_def = x == boolean.Pair ? proof_refl(boolean.Pair) : theory_node(x).definition;
      ThmBody b = *get_thm(pair_def);
      if (b.f == boolean.Pair) {
        Theorem p = apply(data, f == boolean.P0 ? X : Y, b.x, b.y);
        Theorem t = theory_scratch_reserve(1);
        theory_require(rule_substitute1(f == boolean.P0 ? boolean.pair1 : boolean.pair2,
                      pair_def, pair_def, p, t), "unpair");
        return t;
      }
    }
  }
  return theory_define(f, x, y);
}

Theorem proof_app_with(Symbol f, Symbol x, Symbol y, ProofApplication apply, void *data) {
  if (!proof_share_active()) return application_body(f,x,y,apply,data);
  if (x==X && y==Y) return proof_refl(f);
  TheoryNode n=theory_node(f);
  /* Other applications may use callback-supplied equations inside unary
   * normalization. Do not replace those with a cached ordinary normal form.
   * Ordinary definitions are already interned and need no second cache. */
  if (f>Y && !n.constant)
    return application_body(f,x,y,apply,data);
  Symbol out=f==X ? x : f==Y ? y : f;
  Theorem shared=proof_share_get((ThmBody){out,f,x,y});
  if (shared) return shared;
  Theorem result=application_body(f,x,y,apply,data);
  proof_share_save(result);
  return result;
}

static Theorem ordinary_application(void *data, Symbol f, Symbol x, Symbol y) {
  (void)data;
  return proof_app(f,x,y);
}

PROFILE_PROOF(proof_app, (Symbol f, Symbol x, Symbol y), (f, x, y)) {
  bool share_unary=proof_share_active() && theory_node(f).unary && !theory_node(f).constant;
  if (share_unary) {
    Theorem shared=proof_share_get((ThmBody){term(f,x,y),f,x,y});
    if (shared) return shared;
  }
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_app_with(f,x,y,ordinary_application,NULL);
  if (share_unary) proof_share_save(result);
  return theory_scratch_return(mark,result);
}

Symbol term(Symbol f, Symbol x, Symbol y) {
  /* Symbol construction does not need to prove the application. The laws
   * recorded in the theory choose the same normal form as proof_app; callers
   * needing the actual equation still obtain it through that proof API. */
  theory_require(f < theory_symbol_count() && x < theory_symbol_count() && y < theory_symbol_count(),
                 "term symbols");
  if (f == X) return x;
  if (f == Y) return y;
  if (x == X && y == Y) return f;
  TheoryNode node = theory_node(f);
  if (node.constant) return f;
  if (node.unary) {
    if (x == X) return f;
    y = x;
    if ((f == boolean.P0 || f == boolean.P1) &&
        (x == boolean.Pair || theory_node(x).definition)) {
      ThmBody pair = x == boolean.Pair ? (ThmBody){x, x, X, Y}
                                      : *get_thm(theory_node(x).definition);
      if (pair.f == boolean.Pair) return f == boolean.P0 ? pair.x : pair.y;
    }
  }
  return get_thm(theory_define(f, x, y))->out;
}
Symbol unary(Symbol f, Symbol x) { return term(f, x, x); }

typedef struct { Symbol symbol; Theorem proof; } SubstitutionMemo;
typedef struct { Symbol f,x,y; Theorem proof; } SubstitutionApp;
typedef struct {
  Symbol x,y;
  SubstitutionMemo terms[128];
  SubstitutionApp apps[128];
  size_t term_count, app_count;
} Substitution;

static Theorem substitution_app(void *data, Symbol f, Symbol x, Symbol y) {
  Substitution *in=data;
  for (size_t i=0;i<in->app_count;++i) {
    SubstitutionApp *m=&in->apps[i];
    if (m->f==f && m->x==x && m->y==y) return m->proof;
  }
  Theorem result=proof_app_with(f,x,y,substitution_app,in);
  if (in->app_count<128) in->apps[in->app_count++]=(SubstitutionApp){f,x,y,result};
  return result;
}

/* Borrow intermediate results only inside one substitution/instantiation.
 * No recursive scratch reset may invalidate these memo entries. Overflow
 * stops adding entries; the existing checked derivation remains available. */
PROFILE_STATIC_PROOF(substitute_in, (Substitution *in, Symbol s), (in,s)) {
  for (size_t i=0;i<in->term_count;++i)
    if (in->terms[i].symbol==s) return in->terms[i].proof;
  theory_require(s<theory_symbol_count(),"substitution symbol");
  TheoryNode node=theory_node(s);
  Theorem result;
  if (s<2 || node.constant || !node.definition || (in->x==X && in->y==Y))
    result=substitution_app(in,s,in->x,in->y);
  else {
    result=proof_constant_substitute(s,in->x,in->y);
    if (!result) {
      ProofCacheKey key={PROOF_CACHE_SUBSTITUTE,s,in->x,in->y};
      uint64_t started=proof_cache_stats().requests;
      result=proof_cache_get(key);
      if (!result) {
        theory_budget_unfold(s);
        ThmBody b=*get_thm(node.definition);
        Theorem u=substitute_in(in,b.x), v=b.x==b.y ? u : substitute_in(in,b.y);
        Theorem applied=substitution_app(in,b.f,get_thm(u)->out,get_thm(v)->out);
        result=theory_scratch_reserve(1);
        theory_require(rule_substitute2(node.definition,u,v,applied,result),"definition substitution");
        proof_cache_put(key,result,started);
      }
    }
  }
  if (in->term_count<128) in->terms[in->term_count++]=(SubstitutionMemo){s,result};
  return result;
}

PROFILE_PROOF(proof_substitute, (Symbol s, Symbol x, Symbol y), (s,x,y)) {
  theory_require(s<theory_symbol_count(),"substitution symbol");
  TheoryNode node=theory_node(s);
  if (s<2 || node.constant || !node.definition || (x==X && y==Y))
    return proof_app(s,x,y);
  ScratchMark mark=theory_scratch_mark();
  Substitution in;
  in.x=x; in.y=y; in.term_count=in.app_count=0;
  return theory_scratch_return(mark,substitute_in(&in,s));
}

PROFILE_PROOF(proof_instantiate, (Theorem law, Symbol x, Symbol y), (law,x,y)) {
  if (law && x==X && y==Y) return law;
  bool sharing=proof_share_active();
  ProofInstanceKey key;
  if(sharing) {
    key=(ProofInstanceKey){.source=*get_thm(law),.x=x,.y=y};
    Theorem shared=proof_share_instance_get(key);
    if(shared)return shared;
  }
  ScratchMark mark=theory_scratch_mark();
  Substitution in;
  in.x=x; in.y=y; in.term_count=in.app_count=0;
  ThmBody b=*get_thm(law);
  Theorem u=substitute_in(&in,b.x), v=b.x==b.y ? u : substitute_in(&in,b.y);
  Theorem out=substitute_in(&in,b.out), result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(law,u,v,out,result),"law instantiation");
  if(sharing)proof_share_instance_save(key,result);
  return theory_scratch_return(mark,result);
}

PROFILE_PROOF(proof_equation, (Theorem application), (application)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody b = *get_thm(application);
  if (b.x == X && b.y == Y) return application;
  if (b.out == term(b.f, b.x, b.y)) return proof_refl(b.out);
  Theorem rhs = proof_app(b.f, b.x, b.y);
  Theorem t = theory_scratch_reserve(3);
  unique_out(application, rhs, t, t + 1);
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_equation_symm, (Theorem application), (application)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody b = *get_thm(application);
  if (b.x == X && b.y == Y) return proof_symm(application);
  if (b.out == term(b.f, b.x, b.y)) return proof_refl(b.out);
  Theorem rhs = proof_app(b.f, b.x, b.y);
  Theorem t = theory_scratch_reserve(3);
  /* Reverse the application directly, without first making out=rhs(X,Y). */
  unique_out(rhs, application, t, t + 1);
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_symm, (Theorem eq), (eq)) {
  ThmBody h = *get_thm(eq);
  if (h.x == X && h.y == Y && h.out == h.f) return eq;
  ScratchMark mark = theory_scratch_mark();
  Theorem t = theory_scratch_reserve(4);
  eq_symm(eq, t, t + 1);
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_trans, (Theorem first, Theorem second), (first, second)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody a = *get_thm(first), b = *get_thm(second);
  if (!(a.x == X && a.y == Y && b.x == X && b.y == Y && a.f == b.out)) {
    fprintf(stderr, "Nonmatching transitivity steps %llu and %llu:\n",
            (unsigned long long)first, (unsigned long long)second);
    theory_diagnose_theorem("transitivity first",first);
    theory_diagnose_theorem("transitivity second",second);
    theory_diagnose_terms("transitivity middle",a.f,b.out);
  }
  theory_require(a.x == X && a.y == Y && b.x == X && b.y == Y && a.f == b.out,
                "transitivity requires matching equalities");
  if (a.out == a.f) return second;
  if (b.out == b.f) return first;
  if (a.out == b.f) return proof_refl(a.out);
  Theorem t = theory_scratch_reserve(3);
  eq_unfold(first, second, t, t + 1);
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_congruence, (Symbol f, Theorem x_eq, Theorem y_eq), (f, x_eq, y_eq)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody x = *get_thm(x_eq), y = *get_thm(y_eq);
  theory_require(x.x == X && x.y == Y && y.x == X && y.y == Y,
                "congruence requires equalities");
  if (f == X) return x_eq;
  if (f == Y) return y_eq;
  if (theory_node(f).constant) return proof_refl(f);
  /* Unary normalization ignores the second input. Use its diagonal form
   * on both sides rather than proving two discarded off-diagonal calls. */
  if (theory_node(f).unary) { y_eq = x_eq; y = x; }
  if (x.out == x.f && y.out == y.f)
    return proof_refl(term(f, x.out, y.out));
  Theorem left = proof_app(f, x.out, y.out);
  Theorem right = proof_app(f, x.f, y.f);
  if (get_thm(left)->out == get_thm(right)->out)
    return theory_scratch_return(mark, proof_refl(get_thm(left)->out));
  /* right: r=f(c,d), x_eq: a=c(X,Y), y_eq: b=d(X,Y),
   * left: l=f(a,b). SUB2 gives l=r(X,Y) directly. */
  Theorem t = theory_scratch_reserve(1);
  theory_require(rule_substitute2(right, x_eq, y_eq, left, t), "congruence");
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_rewrite_arguments, (Theorem application, Theorem x_eq, Theorem y_eq), (application, x_eq, y_eq)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody a = *get_thm(application), x = *get_thm(x_eq), y = *get_thm(y_eq);
  theory_require(x.x == X && x.y == Y && y.x == X && y.y == Y &&
                 x.out == a.x && y.out == a.y, "application rewrite mismatch");
  if (x.out == x.f && y.out == y.f) return application;
  Theorem u = proof_symm(x_eq), v = x_eq == y_eq ? u : proof_symm(y_eq);
  Theorem out = proof_refl(a.out), t = theory_scratch_reserve(1);
  /* a.out=f(x.out,y.out), x.f=x.out(X,Y), y.f=y.out(X,Y).
   * Preserve the application form, including both arguments of unary f. */
  theory_require(rule_substitute1(application, u, v, out, t), "application rewrite");
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_as_application, (Theorem equality, Symbol f, Symbol x, Symbol y), (equality, f, x, y)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(equality);
  Theorem application = proof_app(f, x, y);
  if(h.x!=X || h.y!=Y)
    theory_diagnose_theorem("proof_as_application expects an equation in X,Y",equality);
  if(h.f!=get_thm(application)->out)
    theory_diagnose_terms("proof_as_application: right endpoint",get_thm(application)->out,h.f);
  theory_require(h.x == X && h.y == Y && h.f == get_thm(application)->out,
                 "application conversion requires matching equality");
  if (f == h.f && x == X && y == Y) return theory_scratch_return(mark, equality);
  if (h.out == get_thm(application)->out) return theory_scratch_return(mark, application);
  Theorem result = theory_scratch_reserve(3);
  eq_unfold(equality, application, result, result + 1);
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(proof_expand, (Symbol f, Symbol x, Symbol y), (f, x, y)) {
  if ((x == X && y == Y) || theory_node(f).constant || !theory_node(f).definition)
    return proof_refl(term(f, x, y));
  ScratchMark mark = theory_scratch_mark();
  Theorem app = proof_app(f, x, y);
  Theorem expanded = proof_substitute(f, x, y);
  Theorem t = theory_scratch_reserve(3);
  unique_out(app, expanded, t, t + 1);
  return theory_scratch_return(mark, t);
}

PROFILE_PROOF(proof_instantiate3, (Theorem law, Symbol x, Symbol y, Symbol z), (law, x, y, z)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_instantiate(law, term(boolean.Pair, x, y), z));
}

PROFILE_PROOF(proof_expand_once, (Symbol f, Symbol x, Symbol y), (f, x, y)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem definition = theory_node(f).definition;
  theory_require(definition != 0, "single-step expansion needs a definition");
  theory_budget_unfold(f);
  ThmBody body = *get_thm(definition);
  Theorem u = proof_app(body.x, x, y);
  Theorem v = body.x == body.y ? u : proof_app(body.y, x, y);
  Symbol first = get_thm(u)->out, second = get_thm(v)->out;
  Theorem applied = proof_app(body.f, first, second);
  Theorem expanded = theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition, u, v, applied, expanded), "single-step expansion");
  Theorem original = proof_app(f, x, y);
  Theorem result = theory_scratch_reserve(3);
  unique_out(original, expanded, result, result + 1);
  return theory_scratch_return(mark, result);
}


static void make_tables(BoolEvaluation *context);
static Theorem evaluate(Symbol s, const BoolEvaluation *context);

static Theorem instance_eq(Theorem law, Symbol x, Symbol y) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_equation(proof_instantiate(law, x, y)));
}

static Theorem not_congruence(Theorem equality) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_congruence(boolean.Not, equality, equality));
}

static Theorem involution(Symbol a) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_symm(instance_eq(boolean.involution, a, Y)));
}

RECIPE2(bool_not_or) {
  ScratchMark mark = theory_scratch_mark();
  /* not(or(a,b)) = not(not(and(not(a),not(b)))) = and(not(a),not(b)). */
  Symbol both_not = term(boolean.And, unary(boolean.Not, a), unary(boolean.Not, b));
  Theorem expanded = not_congruence(proof_expand(boolean.Or, a, b));
  return theory_scratch_return(mark, proof_trans(expanded, involution(both_not)));
}

RECIPE2(bool_not_and) {
  ScratchMark mark = theory_scratch_mark();
  /* Expand or(not(a),not(b)), then cancel both double negations. */
  Theorem expanded = proof_expand(boolean.Or, unary(boolean.Not, a), unary(boolean.Not, b));
  Theorem cancel = proof_congruence(boolean.And, involution(a), involution(b));
  return theory_scratch_return(mark, proof_symm(proof_trans(expanded, not_congruence(cancel))));
}

RECIPE2(bool_or_commutative) {
  ScratchMark mark = theory_scratch_mark();
  /* Commute the and inside the De Morgan definition of or. */
  Theorem commute = instance_eq(boolean.commutative, unary(boolean.Not, a),
                               unary(boolean.Not, b));
  Theorem result = proof_trans(proof_expand(boolean.Or, a, b), not_congruence(commute));
  return theory_scratch_return(mark, proof_trans(result, proof_symm(proof_expand(boolean.Or, b, a))));
}

RECIPE3(bool_or_associative) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a), nb = unary(boolean.Not, b), nc = unary(boolean.Not, c);
  Symbol ab = term(boolean.Or, a, b), bc = term(boolean.Or, b, c);

  /* (a or b) or c = not(and(and(not(a),not(b)),not(c))). */
  Theorem left_inner = proof_congruence(boolean.And, bool_not_or(a, b), proof_refl(nc));
  Theorem left = proof_trans(proof_expand(boolean.Or, ab, c), not_congruence(left_inner));

  /* a or (b or c) = not(and(not(a),and(not(b),not(c)))). */
  Theorem right_inner = proof_congruence(boolean.And, proof_refl(na), bool_not_or(b, c));
  Theorem right = proof_trans(proof_expand(boolean.Or, a, bc), not_congruence(right_inner));

  Theorem associate = proof_equation(proof_instantiate3(boolean.associative, na, nb, nc));
  return theory_scratch_return(mark, proof_trans(proof_trans(left, not_congruence(associate)), proof_symm(right)));
}

RECIPE3(bool_or_distributive) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a), nb = unary(boolean.Not, b), nc = unary(boolean.Not, c);
  Symbol bc = term(boolean.And, b, c);

  /* a or (b and c) = not(and(not(a),or(not(b),not(c)))). */
  Theorem inner = proof_congruence(boolean.And, proof_refl(na), bool_not_and(b, c));
  Theorem result = proof_trans(proof_expand(boolean.Or, a, bc), not_congruence(inner));

  /* Distribute and under the outer negation, then apply De Morgan:
   * not(or(and(na,nb),and(na,nc)))
   *   = and(not(and(na,nb)),not(and(na,nc))). */
  Theorem distribute = proof_equation(proof_instantiate3(boolean.distributive, na, nb, nc));
  result = proof_trans(result, not_congruence(distribute));
  result = proof_trans(result, bool_not_or(term(boolean.And, na, nb), term(boolean.And, na, nc)));

  Theorem right = proof_congruence(boolean.And, proof_expand(boolean.Or, a, b),
                                  proof_expand(boolean.Or, a, c));
  return theory_scratch_return(mark, proof_trans(result, proof_symm(right)));
}

RECIPE1(bool_or_false) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a);
  Theorem inner = proof_congruence(boolean.And, proof_refl(na), proof_refl(boolean.True));
  Theorem identity = proof_symm(instance_eq(boolean.identity, na, Y));
  inner = proof_trans(inner, identity);
  Theorem outer = proof_congruence(boolean.Not, inner, inner);
  Theorem involution = proof_symm(instance_eq(boolean.involution, a, Y));
  return theory_scratch_return(mark, proof_trans(proof_expand(boolean.Or, a, boolean.False),
                     proof_trans(outer, involution)));
}

RECIPE1(bool_or_complement) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a);
  Theorem inner = proof_congruence(boolean.And, proof_refl(na), involution(a));
  inner = proof_trans(inner, instance_eq(boolean.commutative, na, a));
  inner = proof_trans(inner, proof_symm(instance_eq(boolean.complement, a, Y)));
  return theory_scratch_return(mark,
    proof_trans(proof_expand(boolean.Or, a, na), not_congruence(inner)));
}

RECIPE1(bool_and_idempotent) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a), aa = term(boolean.And, a, a);
  Theorem dist = proof_equation(proof_instantiate3(boolean.distributive, a, a, na));
  Theorem left = proof_congruence(boolean.And, proof_refl(a), bool_or_complement(a));
  left = proof_trans(left, proof_symm(instance_eq(boolean.identity, a, Y)));
  Theorem right = proof_congruence(boolean.Or, proof_refl(aa),
                                  proof_symm(instance_eq(boolean.complement, a, Y)));
  right = proof_trans(right, bool_or_false(aa));
  return theory_scratch_return(mark,
    proof_trans(proof_symm(right), proof_trans(proof_symm(dist), left)));
}

RECIPE1(bool_and_false) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a);
  Theorem complement = proof_symm(instance_eq(boolean.complement, a, Y));
  Theorem result = proof_congruence(boolean.And, proof_refl(a), proof_symm(complement));
  Theorem assoc = proof_equation(proof_instantiate3(boolean.associative, a, a, na));
  result = proof_trans(result, proof_symm(assoc));
  result = proof_trans(result, proof_congruence(boolean.And, bool_and_idempotent(a), proof_refl(na)));
  return theory_scratch_return(mark, proof_trans(result, complement));
}

RECIPE1(bool_or_true) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a);
  Theorem inner = proof_congruence(boolean.And, proof_refl(na), involution(boolean.False));
  inner = proof_trans(inner, bool_and_false(na));
  return theory_scratch_return(mark,
    proof_trans(proof_expand(boolean.Or, a, boolean.True), not_congruence(inner)));
}

RECIPE1(bool_implies_refl) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_expand(boolean.Impl, a, a);
  result = proof_trans(result, bool_or_commutative(unary(boolean.Not, a), a));
  return theory_scratch_return(mark, proof_trans(result, bool_or_complement(a)));
}

RECIPE1(bool_implies_true) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_expand(boolean.Impl, boolean.True, a);
  result = proof_trans(result, proof_congruence(boolean.Or, involution(boolean.False), proof_refl(a)));
  result = proof_trans(result, bool_or_commutative(boolean.False, a));
  return theory_scratch_return(mark, proof_trans(result, bool_or_false(a)));
}

/* Fold the distributive/complement reasoning into one reusable theorem. */
RECIPE2(bool_implies_absorption) {
  ScratchMark mark=theory_scratch_mark();
  Symbol na=unary(boolean.Not,a), ab=term(boolean.And,a,b);
  Theorem result=proof_congruence(boolean.And,proof_refl(a),proof_expand(boolean.Impl,a,b));
  result=proof_trans(result,proof_equation(proof_instantiate3(boolean.distributive,a,na,b)));
  result=proof_trans(result,proof_congruence(boolean.Or,
    proof_symm(instance_eq(boolean.complement,a,Y)),proof_refl(ab)));
  result=proof_trans(result,bool_or_commutative(boolean.False,ab));
  return theory_scratch_return(mark,proof_trans(result,bool_or_false(ab)));
}

RECIPE2(bool_implies_restrict) {
  ScratchMark mark=theory_scratch_mark();
  Symbol na=unary(boolean.Not,a), value=term(boolean.Or,na,b);
  Theorem tautology=proof_trans(bool_or_commutative(na,a),bool_or_complement(a));
  Theorem result=proof_expand(boolean.Impl,a,term(boolean.And,a,b));
  result=proof_trans(result,bool_or_distributive(na,a,b));
  result=proof_trans(result,proof_congruence(boolean.And,tautology,proof_refl(value)));
  result=proof_trans(result,instance_eq(boolean.commutative,boolean.True,value));
  result=proof_trans(result,proof_symm(instance_eq(boolean.identity,value,Y)));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(proof_expand(boolean.Impl,a,b))));
}

Theorem bool_implies_meet(Theorem implication) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected True = implies(a,b)");
  Theorem result=proof_symm(bool_implies_absorption(h.x,h.y));
  result=proof_trans(result,proof_congruence(boolean.And,proof_refl(h.x),
    proof_equation_symm(implication)));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(instance_eq(boolean.identity,h.x,Y))));
}

static Theorem true_implication_derive(Symbol a, Symbol unused, Symbol unused2) {
  (void)unused; (void)unused2;
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,proof_as_application(proof_symm(bool_implies_true(a)),
    boolean.Impl,boolean.True,a));
}
static Theorem true_implication(Symbol a) {
  static const ProofRecipe recipe={.library=true,.name="schema True implication",.arity=1,
    .derive=true_implication_derive};
  return proof_recipe_apply(&recipe,a,Y,Y);
}

Theorem bool_apply_implication(Theorem implication, Theorem premise) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication), p = *get_thm(premise);
  theory_require(h.out == boolean.True && h.f == boolean.Impl && p.out == boolean.True &&
                 p.f == h.x && p.x == X && p.y == Y, "implication premise mismatch");
  Theorem value=proof_refl(h.y), truth=proof_refl(boolean.True);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(implication,premise,value,truth,result),"apply implication directly");
  Theorem law=true_implication(h.y), dest=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,truth,value,result,dest),"eliminate True antecedent");
  return theory_scratch_return(mark,dest);
}

Theorem bool_implies_intro(Symbol a, Symbol b, Theorem meet) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(meet);
  theory_require(h.out == term(boolean.And, a, b) && h.f == a && h.x == X && h.y == Y,
                 "implication introduction needs and(a,b)=a");
  Theorem result=proof_trans(proof_symm(bool_implies_refl(a)),
    proof_congruence(boolean.Impl,proof_refl(a),proof_symm(meet)));
  result=proof_trans(result,bool_implies_restrict(a,b));
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,a,b));
}

RECIPE3(bool_implies_distributive) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_expand(boolean.Impl,a,term(boolean.And,b,c));
  result=proof_trans(result,bool_or_distributive(unary(boolean.Not,a),b,c));
  Theorem folded=proof_congruence(boolean.And,proof_expand(boolean.Impl,a,b),proof_expand(boolean.Impl,a,c));
  return theory_scratch_return(mark,proof_trans(result,proof_symm(folded)));
}

static Theorem implications_conjoin_law(Symbol a,Symbol b,Symbol c) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,proof_as_application(proof_symm(bool_implies_distributive(a,b,c)),
    boolean.Impl,a,term(boolean.And,b,c)));
}
Theorem bool_implications_conjoin(Theorem first, Theorem second) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = *get_thm(first), q = *get_thm(second);
  theory_require(p.out == boolean.True && q.out == boolean.True &&
                 p.f == boolean.Impl && q.f == boolean.Impl && p.x == q.x,
                 "conjoined implications need the same antecedent");
  static const ProofRecipe recipe={.library=true,.name="schema conjoin implications.v2",.arity=3,.derive=implications_conjoin_law};
  Theorem facts[]={first,second,proof_instantiate(boolean.identity,boolean.True,Y)};
  Symbol args[]={p.x,p.y,q.y};
  return theory_scratch_return(mark,proof_recipe_apply_facts(&recipe,args,3,facts));
}

Theorem bool_implies_antisymm(Theorem forward, Theorem backward) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = *get_thm(forward), q = *get_thm(backward);
  theory_require(p.out == boolean.True && q.out == boolean.True &&
                 p.f == boolean.Impl && q.f == boolean.Impl && p.x == q.y && p.y == q.x,
                 "antisymmetry requires converse implications");
  Theorem result = proof_symm(bool_implies_meet(forward));
  result = proof_trans(result, proof_equation(proof_instantiate(boolean.commutative, p.x, p.y)));
  return theory_scratch_return(mark, proof_trans(result, bool_implies_meet(backward)));
}

RECIPE1(bool_or_idempotent) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a);
  Theorem result = proof_expand(boolean.Or, a, a);
  Theorem same = bool_and_idempotent(na);
  result = proof_trans(result, proof_congruence(boolean.Not, same, same));
  Theorem involution = proof_equation_symm(proof_instantiate(boolean.involution, a, Y));
  return theory_scratch_return(mark, proof_trans(result, involution));
}

/* Resolution for arbitrary Boolean values, packaged before supplying the
 * two proved implications. No rounding or truth-table expansion is needed. */
RECIPE3_AS(bool_implies_chain, false) {
  ScratchMark mark=theory_scratch_mark();
  Symbol p=term(boolean.Impl,a,b), q=term(boolean.Impl,b,c);
  Symbol h=term(boolean.And,p,q), ab=term(boolean.And,a,b);
  Theorem norm=instance_eq(boolean.commutative,h,a);
  norm=proof_trans(norm,proof_equation_symm(proof_instantiate3(boolean.associative,a,p,q)));
  norm=proof_trans(norm,proof_congruence(boolean.And,bool_implies_absorption(a,b),proof_refl(q)));
  norm=proof_trans(norm,proof_equation(proof_instantiate3(boolean.associative,a,b,q)));
  norm=proof_trans(norm,proof_congruence(boolean.And,proof_refl(a),bool_implies_absorption(b,c)));
  norm=proof_trans(norm,proof_equation_symm(proof_instantiate3(boolean.associative,a,b,c)));
  Theorem result=proof_rewrite_arguments(bool_and_projection(ab,c,true),proof_symm(norm),proof_refl(c));
  result=proof_trans(proof_equation(result),bool_implies_curry(h,a,c));
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,h,term(boolean.Impl,a,c)));
}

static Theorem implication_chain_meet(Symbol a,Symbol b,Symbol c) {
  ScratchMark mark=theory_scratch_mark();
  Symbol h=term(boolean.And,term(boolean.Impl,a,b),term(boolean.Impl,b,c)),r=term(boolean.Impl,a,c);
  Theorem t=bool_implies_meet(bool_implies_chain(a,b,c));
  t=proof_trans(instance_eq(boolean.commutative,r,h),t);
  return theory_scratch_return(mark,proof_as_application(proof_symm(t),boolean.And,r,h));
}
Theorem bool_implication_transitive(Theorem first, Theorem second) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = *get_thm(first), q = *get_thm(second);
  if(p.out!=boolean.True || q.out!=boolean.True || p.f!=boolean.Impl || q.f!=boolean.Impl) {
    theory_diagnose_theorem("implication composition: first",first);
    theory_diagnose_theorem("implication composition: second",second);
  }
  if(p.out==boolean.True && q.out==boolean.True && p.f==boolean.Impl && q.f==boolean.Impl && p.y!=q.x)
    theory_diagnose_terms("implication composition: middle formula",q.x,p.y);
  theory_require(p.out == boolean.True && q.out == boolean.True &&
                 p.f == boolean.Impl && q.f == boolean.Impl && p.y == q.x,
                 "implication composition needs a matching middle formula");
  if (p.x==p.y) return second;
  if (q.x==q.y) return first;
  static const ProofRecipe recipe={.library=true,.name="schema implication chain meet",.arity=3,.derive=implication_chain_meet};
  Theorem truth=proof_refl(boolean.True);
  Theorem facts[]={first,second,proof_instantiate(boolean.identity,boolean.True,Y)};
  Symbol args[]={p.x,p.y,q.y};
  Theorem law=proof_recipe_apply_facts(&recipe,args,3,facts);
  Symbol conclusion=term(boolean.Impl,p.x,q.y);
  Theorem value=proof_refl(conclusion),identity=proof_instantiate(boolean.identity,conclusion,Y);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(identity,value,truth,law,result),"compose implications directly");
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,p.x,q.y));
}

static Theorem and_projection_derive(Symbol a, Symbol b, bool second) {
  ScratchMark mark = theory_scratch_mark();
  if (!second) {
    Theorem result = bool_and_projection(b, a, true);
    Theorem commute = proof_equation(proof_instantiate(boolean.commutative, a, b));
    result = proof_trans(proof_equation(result),
                        proof_congruence(boolean.Impl, proof_symm(commute), proof_refl(a)));
    return theory_scratch_return(mark,proof_as_application(result, boolean.Impl, term(boolean.And, a, b), a));
  }
  Theorem meet = proof_equation(proof_instantiate3(boolean.associative, a, b, b));
  meet = proof_trans(meet, proof_congruence(boolean.And, proof_refl(a), bool_and_idempotent(b)));
  return theory_scratch_return(mark,bool_implies_intro(term(boolean.And,a,b),b,meet));
}
static Theorem projection_first(Symbol a, Symbol b, Symbol c) {
  (void)c; return and_projection_derive(a,b,false);
}
static Theorem projection_second(Symbol a, Symbol b, Symbol c) {
  (void)c; return and_projection_derive(a,b,true);
}
Theorem bool_and_projection(Symbol a, Symbol b, bool second) {
  static const ProofRecipe first={.library=true,.name="bool_and_projection_left",.arity=2,.derive=projection_first};
  static const ProofRecipe last={.library=true,.name="bool_and_projection_right",.arity=2,.derive=projection_second};
  return proof_recipe_apply(second ? &last : &first,a,b,Y);
}

RECIPE3(bool_implies_curry) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a), nb = unary(boolean.Not, b);
  Theorem result = proof_expand(boolean.Impl, term(boolean.And, a, b), c);
  result = proof_trans(result, proof_congruence(boolean.Or, bool_not_and(a, b), proof_refl(c)));
  result = proof_trans(result, bool_or_associative(na, nb, c));
  result = proof_trans(result, proof_congruence(boolean.Or, proof_refl(na),
                                               proof_symm(proof_expand(boolean.Impl, b, c))));
  return theory_scratch_return(mark,
    proof_trans(result, proof_symm(proof_expand(boolean.Impl, a, term(boolean.Impl, b, c)))));
}

RECIPE2(bool_implies_not_and) {
  ScratchMark mark=theory_scratch_mark();
  Theorem negated=bool_not_and(a,unary(boolean.Not,b));
  negated=proof_trans(negated,proof_congruence(boolean.Or,
    proof_refl(unary(boolean.Not,a)),involution(b)));
  return theory_scratch_return(mark,proof_trans(proof_expand(boolean.Impl,a,b),proof_symm(negated)));
}

RECIPE2(bool_implies_contrapositive) {
  ScratchMark mark = theory_scratch_mark();
  Symbol na = unary(boolean.Not, a), nb = unary(boolean.Not, b);
  Theorem left = proof_trans(proof_expand(boolean.Impl, a, b), bool_or_commutative(na, b));
  Theorem right = proof_expand(boolean.Impl, nb, na);
  Theorem involution = proof_equation_symm(proof_instantiate(boolean.involution, b, Y));
  right = proof_trans(right, proof_congruence(boolean.Or, involution, proof_refl(na)));
  return theory_scratch_return(mark, proof_trans(left, proof_symm(right)));
}

RECIPE3_AS(bool_or_eliminate, false) {
  ScratchMark mark=theory_scratch_mark();
  Symbol na=unary(boolean.Not,a), nb=unary(boolean.Not,b), nc=unary(boolean.Not,c);
  Symbol either=term(boolean.Or,a,b);
  /* (a -> c) && (b -> c) = (a || b) -> c. Contraposition turns the
   * conjunction into two implications with the common antecedent !c. */
  Theorem combine=proof_congruence(boolean.And,
    bool_implies_contrapositive(a,c),bool_implies_contrapositive(b,c));
  combine=proof_trans(combine,proof_symm(bool_implies_distributive(nc,na,nb)));
  combine=proof_trans(combine,proof_congruence(boolean.Impl,
    proof_refl(nc),proof_symm(bool_not_or(a,b))));
  combine=proof_trans(combine,proof_symm(bool_implies_contrapositive(either,c)));
  /* Absorption changes the whole premise into (a || b) && c; project c. */
  Theorem meet=proof_trans(proof_congruence(boolean.And,proof_refl(either),combine),
    bool_implies_absorption(either,c));
  return theory_scratch_return(mark,proof_rewrite_arguments(
    bool_and_projection(either,c,true),proof_symm(meet),proof_refl(c)));
}

static Theorem or_intro_derive(Symbol a, Symbol b, bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol na=unary(boolean.Not,a), nb=unary(boolean.Not,b);
  Symbol selected=second ? b : a, negated=second ? nb : na;
  Symbol both=term(boolean.And,na,nb), either=term(boolean.Or,a,b);
  /* and(!a,!b) -> !a (or !b), contraposed, is the desired inclusion. */
  Theorem result=proof_trans(proof_equation(bool_and_projection(na,nb,second)),
    bool_implies_contrapositive(both,negated));
  result=proof_trans(result,proof_congruence(boolean.Impl,involution(selected),
    proof_symm(proof_expand(boolean.Or,a,b))));
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,selected,either));
}
static Theorem or_intro_first(Symbol a, Symbol b, Symbol unused) {
  (void)unused; return or_intro_derive(a,b,false);
}
static Theorem or_intro_second(Symbol a, Symbol b, Symbol unused) {
  (void)unused; return or_intro_derive(a,b,true);
}
Theorem bool_or_intro(Symbol a, Symbol b, bool second) {
  static const ProofRecipe first={.library=true,.name="bool_or_intro_left",.arity=2,.derive=or_intro_first};
  static const ProofRecipe last={.library=true,.name="bool_or_intro_right",.arity=2,.derive=or_intro_second};
  return proof_recipe_apply(second ? &last : &first,a,b,Y);
}

RECIPE2_AS(bool_contradiction, false) {
  ScratchMark mark=theory_scratch_mark();
  /* False -> b expands to True || b. Replace False by a && !a. */
  Theorem empty=proof_trans(proof_expand(boolean.Impl,boolean.False,b),
    bool_or_commutative(boolean.True,b));
  empty=proof_trans(empty,bool_or_true(b));
  Theorem law=proof_as_application(proof_symm(empty),boolean.Impl,boolean.False,b);
  Theorem complement=proof_equation(proof_instantiate(boolean.complement,a,Y));
  return theory_scratch_return(mark,proof_rewrite_arguments(law,complement,proof_refl(b)));
}

static void make_tables(BoolEvaluation *context) {
  Symbol t = boolean.True, f = boolean.False;
  theory_require(t && f, "initialize axioms before Boolean evaluation");
  context->not_table[0] = proof_refl(t); /* true is defined as not(false) */
  context->not_table[1] = proof_symm(instance_eq(boolean.involution, f, Y));
  context->and_table[1][1] = proof_symm(instance_eq(boolean.identity, t, Y));

  /* complement(t): false = and(t, not(t)); rewrite not(t) to false. */
  Theorem complement = instance_eq(boolean.complement, t, Y);
  Theorem rewrite_not = proof_congruence(boolean.And, proof_refl(t), context->not_table[1]);
  context->and_table[1][0] = proof_symm(proof_trans(complement, rewrite_not));
  Theorem commute = instance_eq(boolean.commutative, f, t);
  context->and_table[0][1] = proof_trans(commute, context->and_table[1][0]);

  /* Derive false and false = false, rather than assuming a truth table.
   * Distributivity at (false,false,true) gives
   * false and (false or true) = (false and false) or (false and true).
   * The left reduces to false using the three entries already proved;
   * the right reduces to false and false using a or false = a. */
  Theorem dist = proof_equation(proof_instantiate3(boolean.distributive, f, f, t));
  Symbol left = get_thm(dist)->out;
  Symbol ff = term(boolean.And, f, f);
  Theorem left_value = evaluate(left, context);
  Theorem right = proof_congruence(boolean.Or, proof_refl(ff), context->and_table[0][1]);
  right = proof_trans(right, bool_or_false(ff));
  context->and_table[0][0] = proof_trans(proof_symm(right),
                              proof_trans(proof_symm(dist), left_value));
}

static Theorem evaluate(Symbol s, const BoolEvaluation *context) {
  ScratchMark mark = theory_scratch_mark();
  theory_require(s < theory_symbol_count(), "evaluation symbol");
  if (s == boolean.True || s == boolean.False) return theory_scratch_return(mark, proof_refl(s));
  theory_require(theory_node(s).definition != 0, "evaluation needs a closed Boolean term");
  ThmBody b = *get_thm(theory_node(s).definition);
  Theorem x = evaluate(b.x, context), y = b.x == b.y ? x : evaluate(b.y, context);
  Symbol xv = get_thm(x)->f, yv = get_thm(y)->f;
  Theorem args = proof_congruence(b.f, x, y), value;
  if (b.f == boolean.Not) {
    value = context->not_table[xv == boolean.True];
  } else if (b.f == boolean.And) {
    value = context->and_table[xv == boolean.True][yv == boolean.True];
    theory_require(value != 0, "Boolean table dependency");
  } else {
    theory_require(b.f >= 2 && theory_node(b.f).definition != 0 && !theory_node(b.f).constant,
                  "evaluation needs a Boolean connective");
    Theorem expanded = proof_expand(b.f, xv, yv);
    Symbol expression = get_thm(expanded)->f;
    value = proof_trans(expanded, evaluate(expression, context));
  }
  Theorem result = proof_trans(args, value);
  return theory_scratch_return(mark, result);
}

Theorem bool_evaluate(Symbol s) {
  ScratchMark mark = theory_scratch_mark();
  BoolEvaluation context = {0};
  make_tables(&context);
  return theory_scratch_return(mark, evaluate(s, &context));
}

void bool_evaluation_prepare(BoolEvaluation *context) {
  *context = (BoolEvaluation){0};
  make_tables(context);
}

Theorem bool_evaluate_with(Symbol s, const BoolEvaluation *context) {
  return evaluate(s, context);
}

void print_symbol(Symbol s) {
  if (s == X) { printf("X"); return; }
  if (s == Y) { printf("Y"); return; }
  if (s == boolean.True) { printf("true"); return; }
  if (s == boolean.False) { printf("false"); return; }
  if (s == boolean.Or) { printf("or"); return; }
  if (s == boolean.Impl) { printf("implies"); return; }
  if (prover_library_matches(s, LIB_IFF)) { printf("iff"); return; }
  if (prover_library_matches(s, LIB_XOR)) { printf("xor"); return; }
  if (s < theory_symbol_count() && theory_node(s).name) { printf("%s", theory_node(s).name); return; }
  printf("n%" PRIu64, s);
}

void print_thm(Theorem t) {
  ThmBody b = *get_thm(t);
  print_symbol(b.out);
  printf(" = ");
  print_symbol(b.f);
  printf("(");
  print_symbol(b.x);
  printf(", ");
  print_symbol(b.y);
  printf(")\n");
}

static Theorem complement_conjunction_derive(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol guard=term(boolean.And,a,b);
  return proof_as_application(proof_symm(bool_not_and(a,b)),boolean.Not,guard,guard);
}
Theorem bool_complement_conjunction(Theorem conjunction,Theorem left,Theorem right) {
  ThmBody g=*get_thm(conjunction),a=*get_thm(left),b=*get_thm(right);
  theory_require(g.f==boolean.And && a.f==boolean.Not && a.x==g.x && a.y==g.x &&
                 b.f==boolean.Not && b.x==g.y && b.y==g.y,"complement conjunction facts");
  const ProofRecipe recipe={.name="Boolean complement conjunction application.v1",.arity=2,
                            .derive=complement_conjunction_derive};
  Symbol args[]={g.x,g.y};Theorem facts[]={conjunction,left,right};
  Theorem result=proof_recipe_apply_facts(&recipe,args,3,facts);
  theory_require(get_thm(result)->f==boolean.Not && get_thm(result)->x==g.out &&
                 get_thm(result)->y==g.out,"complement preserves conjunction root");
  return result;
}
