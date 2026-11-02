#include <string.h>
#include "equality.h"

static Theorem weak, split[2], block[2], finish, zero_and, and_zero, zero_or, or_zero, excluded;
static Theorem distribute, distribute_left, distribute_right, distribute_out, distribute_either;
static Symbol A(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol O(Symbol a, Symbol b) { return term(boolean.Or,a,b); }
static Symbol N(Symbol a) { return unary(boolean.Not,a); }
static Theorem assoc(Symbol a, Symbol b, Symbol c) {
  return proof_equation(proof_instantiate3(boolean.associative,a,b,c));
}
static Theorem commute(Symbol a, Symbol b) {
  return proof_equation(proof_instantiate(boolean.commutative,a,b));
}
static Theorem raw(Theorem t, Symbol f, Symbol a, Symbol b) {
  return proof_as_application(t,f,a,b);
}
static Theorem sub1(Theorem law, Theorem u, Theorem v, Theorem out) {
  Theorem r=theory_scratch_reserve(1);
  theory_require(rule_substitute1(law,u,v,out,r),"SAT equation SUB1");
  return r;
}
static Theorem sub2(Theorem law, Theorem u, Theorem v, Theorem out) {
  Theorem r=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,u,v,out,r),"SAT equation SUB2");
  return r;
}

/* a | (a & b) = a, using a=(a&b)|(a&!b) and OR idempotence.
 * Only needed while preparing the generic split laws. */
static Theorem or_absorb(Symbol a, Symbol b) {
  Symbol ab=A(a,b), anb=A(a,N(b));
  Theorem expand=proof_congruence(boolean.And,proof_refl(a),bool_or_complement(b));
  expand=proof_trans(expand,proof_symm(proof_equation(proof_instantiate(boolean.identity,a,Y))));
  expand=proof_trans(proof_symm(expand),proof_equation(proof_instantiate3(boolean.distributive,a,b,N(b))));
  Theorem r=proof_congruence(boolean.Or,expand,proof_refl(ab));
  r=proof_trans(r,bool_or_associative(ab,anb,ab));
  r=proof_trans(r,proof_congruence(boolean.Or,proof_refl(ab),bool_or_commutative(anb,ab)));
  r=proof_trans(r,proof_symm(bool_or_associative(ab,ab,anb)));
  r=proof_trans(r,proof_congruence(boolean.Or,bool_or_idempotent(ab),proof_refl(anb)));
  return proof_trans(r,proof_symm(expand));
}
static Theorem and_or_absorb(Symbol a, Symbol b) {
  Theorem r=proof_equation(proof_instantiate3(boolean.distributive,a,a,b));
  r=proof_trans(r,proof_congruence(boolean.Or,bool_and_idempotent(a),proof_refl(A(a,b))));
  return proof_trans(r,or_absorb(a,b));
}

void sat_equality_prepare(void) {
  ScratchMark mark=theory_scratch_mark();
  and_zero=theory_keep(raw(proof_symm(bool_and_false(X)),boolean.And,X,boolean.False));
  zero_and=theory_keep(raw(proof_trans(proof_symm(bool_and_false(X)),commute(X,boolean.False)),
                          boolean.And,boolean.False,X));
  or_zero=theory_keep(raw(proof_symm(bool_or_false(X)),boolean.Or,X,boolean.False));
  zero_or=theory_keep(raw(proof_symm(bool_or_false(boolean.False)),boolean.Or,boolean.False,boolean.False));
  excluded=theory_keep(raw(proof_symm(bool_or_complement(X)),boolean.Or,X,N(X)));
  /* Put the clause's children together in X and the changing mask in Y.
   * Their pair/projection certificates are then reusable across RUP steps. */
  distribute=theory_keep(proof_instantiate3(boolean.distributive,Y,boolean.P0,boolean.P1));
  ThmBody d=*get_thm(distribute);
  distribute_left=theory_node(d.x).definition;
  distribute_right=theory_node(d.y).definition;
  distribute_out=theory_node(d.out).definition;
  distribute_either=theory_node(get_thm(distribute_out)->y).definition;
  Symbol a=boolean.P0,b=boolean.P1,c=Y;
  Theorem r=assoc(a,b,c);
  r=proof_trans(r,proof_congruence(boolean.And,proof_refl(a),commute(b,c)));
  r=proof_trans(r,proof_symm(assoc(a,c,b)));
  weak=theory_keep(raw(r,boolean.And,A(a,c),b));
  for (unsigned side=0;side<2;++side) {
    Symbol child=side ? c : b, other=side ? b : c, either=O(b,c);
    Theorem inner=commute(either,child);
    if (side) inner=proof_trans(inner,proof_congruence(boolean.And,proof_refl(child),bool_or_commutative(b,c)));
    inner=proof_trans(inner,and_or_absorb(child,other));
    r=proof_trans(assoc(a,either,child),proof_congruence(boolean.And,proof_refl(a),inner));
    split[side]=theory_keep(raw(proof_symm(r),boolean.And,A(a,either),child));
  }
  for (unsigned side=0;side<2;++side) {
    Symbol first=side ? N(Y) : Y, second=side ? Y : N(Y);
    Theorem complement=proof_equation(proof_instantiate(boolean.complement,Y,X));
    if (side) complement=proof_trans(complement,commute(Y,N(Y)));
    r=proof_trans(assoc(X,first,second),proof_congruence(boolean.And,proof_refl(X),proof_symm(complement)));
    block[side]=theory_keep(raw(r,boolean.And,X,boolean.False));
  }
  /* a & !(a & !b) = (a & !a) | (a & b) = a & b. */
  r=proof_congruence(boolean.And,proof_refl(X),bool_not_and(X,N(Y)));
  Theorem invol=proof_equation(proof_instantiate(boolean.involution,Y,X));
  r=proof_trans(r,proof_congruence(boolean.And,proof_refl(X),
    proof_congruence(boolean.Or,proof_refl(N(X)),proof_symm(invol))));
  r=proof_trans(r,proof_equation(proof_instantiate3(boolean.distributive,X,N(X),Y)));
  r=proof_trans(r,proof_congruence(boolean.Or,
    proof_symm(proof_equation(proof_instantiate(boolean.complement,X,Y))),proof_refl(A(X,Y))));
  r=proof_trans(r,bool_or_commutative(boolean.False,A(X,Y)));
  r=proof_trans(r,bool_or_false(A(X,Y)));
  finish=theory_keep(raw(proof_symm(r),boolean.And,X,N(A(X,N(Y)))));
  theory_scratch_reset(mark);
}

Theorem sat_not(Symbol x) {
  ScratchMark mark=theory_scratch_mark();
  Theorem definition=theory_node(x).definition;
  if (definition) {
    ThmBody h=*get_thm(definition);
    if (h.f==X || h.f==Y) {
      Symbol value=h.f==X ? h.x : h.y;
      Theorem alias=proof_equation(definition), inner=sat_not(value);
      Theorem r=sub1(inner,alias,alias,proof_refl(get_thm(inner)->out));
      return theory_scratch_return(mark,r);
    }
    if (h.f==boolean.Not && h.x==h.y) {
      Theorem r=sub1(boolean.involution,definition,definition,proof_app(X,h.x,h.y));
      return theory_scratch_return(mark,r);
    }
  }
  /* Not itself is the normalized unary application Not(X,X). */
  if (x==boolean.Not) return theory_scratch_return(mark,boolean.involution);
  return theory_scratch_return(mark,proof_app(boolean.Not,x,x));
}

/* A small template evaluator with fact-directed applications. A supplied
 * equality is consumed as a kernel premise, never used as an unchecked rule.
 * In particular distribution consumes the false child products before any
 * expanded masked disjunction could be allocated. */
typedef struct {
  Symbol a,b;
  const Theorem *facts;
  size_t nf,used;
  struct { Symbol s; Theorem t; } memo[64];
} Instance;
static Theorem evaluate(Instance *in, Symbol s);
static Theorem simple(Theorem law, Symbol a) {
  return proof_instantiate(law,a,Y);
}
Theorem sat_and(Symbol a, Symbol b) {
  if (a==boolean.False) return simple(zero_and,b);
  if (b==boolean.False) return simple(and_zero,a);
  if (b==boolean.True) return simple(boolean.identity,a);
  return proof_app(boolean.And,a,b);
}
static Theorem application(Instance *in, Symbol f, Symbol a, Symbol b) {
  for (size_t i=0;i<in->nf;++i) {
    ThmBody h=*get_thm(in->facts[i]);
    if (h.f==f && h.x==a && h.y==b) return in->facts[i];
  }
  if (f==boolean.Not) {
    Theorem r=sat_not(a);
    if (a!=b) {
      Theorem p=proof_app(X,a,b);
      r=sub2(boolean.not_unary,p,p,r);
    }
    return r;
  }
  if (f==boolean.And) return sat_and(a,b);
  if (f==boolean.Or && a==boolean.False && b==boolean.False) return zero_or;
  if (f==boolean.Or && b==boolean.False) return simple(or_zero,a);
  return proof_app(f,a,b);
}
static Theorem evaluate(Instance *in, Symbol s) {
  for (size_t i=0;i<in->used;++i) if (in->memo[i].s==s) return in->memo[i].t;
  Theorem r;
  TheoryNode node=theory_node(s);
  if (s<=Y || s==boolean.And || s==boolean.Or || s==boolean.Not || s==boolean.P0 ||
      s==boolean.P1 || s==boolean.Pair || node.constant || !node.definition)
    r=application(in,s,in->a,in->b);
  else {
    ThmBody h=*get_thm(node.definition);
    Theorem a=evaluate(in,h.x), b=h.x==h.y ? a : evaluate(in,h.y);
    Theorem app=application(in,h.f,get_thm(a)->out,get_thm(b)->out);
    r=sub2(node.definition,a,b,app);
  }
  theory_require(in->used<64,"SAT equation template capacity");
  in->memo[in->used].s=s; in->memo[in->used++].t=r;
  return r;
}
static Theorem instance(Theorem law, Symbol a, Symbol b, const Theorem *facts, size_t nf) {
  ScratchMark mark=theory_scratch_mark();
  Instance in={.a=a,.b=b,.facts=facts,.nf=nf};
  ThmBody h=*get_thm(law);
  Theorem u=evaluate(&in,h.x), v=h.x==h.y ? u : evaluate(&in,h.y);
  Theorem app=application(&in,h.f,get_thm(u)->out,get_thm(v)->out);
  Theorem r=sub2(law,u,v,app);
  if (h.out==boolean.And || h.out==boolean.Or || h.out==boolean.Not)
    return theory_scratch_return(mark,r);
  ThmBody out=*get_thm(theory_node(h.out).definition);
  theory_require(out.out==h.out,"SAT template conclusion definition");
  u=evaluate(&in,out.x); v=out.x==out.y ? u : evaluate(&in,out.y);
  r=sub1(theory_node(h.out).definition,u,v,r);
  return theory_scratch_return(mark,r);
}

Theorem sat_false_or(Theorem clause, Theorem left, Theorem right) {
  return sat_false_or_cached(clause,left,right,NULL);
}
Theorem sat_false_or_cached(Theorem clause, Theorem left, Theorem right, SatOrCache *cache) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause), l=*get_thm(left), r=*get_thm(right);
  theory_require(c.f==boolean.Or && l.out==boolean.False && r.out==boolean.False &&
    l.f==boolean.And && r.f==boolean.And && l.x==r.x && l.y==c.x && r.y==c.y,"SAT false disjunction");
  SatOrCache temporary={0}; bool persistent=cache!=NULL;
  if (!cache) cache=&temporary;
  if (!cache->first) {
    cache->pair=term(boolean.Pair,c.x,c.y);
    cache->first=cache->pair==boolean.Pair ? boolean.pair1 : proof_app(boolean.P0,cache->pair,cache->pair);
    cache->second=cache->pair==boolean.Pair ? boolean.pair2 : proof_app(boolean.P1,cache->pair,cache->pair);
    if (persistent) { theory_keep(cache->first); theory_keep(cache->second); }
  }
  theory_require(get_thm(cache->first)->out==c.x && get_thm(cache->second)->out==c.y,"cached OR projection endpoints");
  Theorem x=proof_app(X,cache->pair,l.x), y=proof_app(Y,cache->pair,l.x);
  Theorem a=sub2(boolean.p0_unary,x,x,cache->first);
  Theorem b=sub2(boolean.p1_unary,x,x,cache->second);
  Theorem u=sub2(distribute_left,y,a,left), v=sub2(distribute_right,y,b,right);
  Theorem zero=sub2(distribute,u,v,zero_or);
  Theorem either=sub2(distribute_either,a,b,clause);
  Theorem result=sub1(distribute_out,y,either,zero);
  return theory_scratch_return(mark,result);
}
Theorem sat_false_split(Theorem clause, Theorem parent, bool right) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause), p=*get_thm(parent);
  theory_require(c.f==boolean.Or && p.out==boolean.False && p.f==boolean.And && p.y==c.out,"SAT split falsity");
  Theorem facts[]={parent,clause};
  Theorem result=instance(split[right],term(boolean.Pair,p.x,c.x),c.y,facts,2);
  return theory_scratch_return(mark,result);
}
Theorem sat_false_weaken(Theorem fact, Symbol extra) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(fact);
  theory_require(h.out==boolean.False && h.f==boolean.And,"SAT weaken falsity");
  Theorem r=instance(weak,term(boolean.Pair,h.x,extra),h.y,&fact,1);
  return theory_scratch_return(mark,r);
}
Theorem sat_absorb_weaken(Theorem fact, Symbol extra) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(fact);
  theory_require(h.f==boolean.And && h.out==h.x,"SAT weaken absorption");
  Theorem r=instance(weak,term(boolean.Pair,h.x,extra),h.y,&fact,1);
  return theory_scratch_return(mark,r);
}
Theorem sat_block(Symbol mask, Symbol literal, bool negated_first) {
  return instance(block[negated_first],mask,literal,NULL,0);
}
Theorem sat_finish(Symbol cnf, Symbol clause, Theorem false_complement) {
  return instance(finish,cnf,clause,&false_complement,1);
}
Theorem sat_false_alias(Theorem fact, Theorem alias) {
  ScratchMark mark=theory_scratch_mark();
  Theorem eq=proof_equation(alias);
  ThmBody h=*get_thm(fact);
  theory_require(h.out==boolean.False && h.f==boolean.And && h.y==get_thm(eq)->f,"SAT false alias");
  Theorem r=sub1(fact,proof_refl(h.x),eq,proof_refl(boolean.False));
  return theory_scratch_return(mark,r);
}
Theorem sat_false_collapse(Theorem false_fact, Theorem absorption) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(absorption), f=*get_thm(false_fact);
  theory_require(h.out==h.x && h.f==boolean.And && f.out==boolean.False &&
                 f.f==h.f && f.x==h.x && f.y==h.y,"SAT collapse false product");
  Theorem r=sub2(absorption,proof_refl(h.x),proof_refl(h.y),false_fact);
  return theory_scratch_return(mark,r);
}
Theorem sat_false_unfold(Theorem equality, Theorem app) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(app), e=*get_thm(equality);
  if (!(e.out==boolean.False && e.f==h.out && e.x==X && e.y==Y)) {
    fprintf(stderr,"unfold: equality %llu=%llu(%llu,%llu); app %llu=%llu(%llu,%llu)\n",
      (unsigned long long)e.out,(unsigned long long)e.f,(unsigned long long)e.x,(unsigned long long)e.y,
      (unsigned long long)h.out,(unsigned long long)h.f,(unsigned long long)h.x,(unsigned long long)h.y);
  }
  theory_require(e.out==boolean.False && e.f==h.out && e.x==X && e.y==Y,"SAT unfold false mask");
  Theorem r=sub1(app,proof_refl(h.x),proof_refl(h.y),equality);
  return theory_scratch_return(mark,r);
}
Theorem sat_opposites(Theorem positive, Theorem negative, Symbol variable) {
  ScratchMark mark=theory_scratch_mark();
  Theorem tautology=proof_instantiate(excluded,variable,Y);
  Theorem both=sat_false_or(tautology,positive,negative);
  Theorem identity=simple(boolean.identity,get_thm(both)->x);
  Theorem r=sat_false_collapse(both,identity);
  return theory_scratch_return(mark,r);
}

Theorem sat_false_global(Theorem fact,Theorem truth) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(fact),t=*get_thm(truth);
  theory_require(h.out==boolean.False && h.f==boolean.And && t.out==boolean.True &&
    t.f==h.y && t.x==X && t.y==Y,"SAT globally true clause");
  Theorem mask=proof_refl(h.x),zero=proof_refl(boolean.False);
  /* Substitute True=clause directly into False=mask&clause. */
  Theorem product=sub1(fact,mask,truth,zero);
  Theorem identity=sat_and(h.x,boolean.True);
  Theorem result=sub2(identity,mask,proof_refl(boolean.True),product);
  return theory_scratch_return(mark,result);
}
