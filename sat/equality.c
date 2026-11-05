#include <string.h>
#include "equality.h"
#include "prover/core/recipes.h"

static Theorem weak, split[2], block[2], finish, zero_and, and_zero, zero_or, or_zero, excluded;
static Theorem binary_unit[2], binary_global[2], duplicate_unit, unit_block[2], unit_false_diagonal;
static Symbol unit_mask;
static Theorem finish_identity;
static Symbol finish_mask;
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
  binary_unit[0]=binary_unit[1]=unit_false_diagonal=0;
  binary_global[0]=binary_global[1]=0;
  duplicate_unit=0;
  finish_identity=0;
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
  /* Both polarities consume the supplied absorption directly. */
  Theorem identity_x=proof_refl(X),identity_y=proof_refl(Y),identity_false=proof_refl(boolean.False);
  for (unsigned side=0;side<2;++side) {
    Theorem zero=sub2(block[side],identity_x,identity_false,and_zero);
    Theorem definition=theory_node(get_thm(block[side])->out).definition;
    ThmBody product=*get_thm(definition);
    Theorem left=proof_refl(product.x),right=side ? identity_y : proof_refl(product.y);
    unit_block[side]=theory_keep(sub1(definition,left,right,zero));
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
  size_t nf,used,fact_uses;
  struct { Symbol s; Theorem t; bool uses_fact; } memo[64];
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
    if (h.f==f && h.x==a && h.y==b) { ++in->fact_uses; return in->facts[i]; }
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
  for (size_t i=0;i<in->used;++i) if (in->memo[i].s==s) {
    in->fact_uses+=in->memo[i].uses_fact;
    return in->memo[i].t;
  }
  size_t before=in->fact_uses;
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
  in->memo[in->used].s=s; in->memo[in->used].t=r;
  in->memo[in->used++].uses_fact=in->fact_uses!=before;
  return r;
}
static Theorem instance(Theorem law, Symbol a, Symbol b, const Theorem *facts, size_t nf) {
  ScratchMark mark=theory_scratch_mark();
  Instance in={.a=a,.b=b,.facts=facts,.nf=nf};
  ThmBody h=*get_thm(law);
  Theorem u=evaluate(&in,h.x), v=h.x==h.y ? u : evaluate(&in,h.y);
  /* Supplied facts reduce the template's inner applications. The outer
   * application establishes the result and must keep its normal shape. */
  in.nf=0;
  Theorem app=application(&in,h.f,get_thm(u)->out,get_thm(v)->out);
  Theorem r=sub2(law,u,v,app);
  if (h.out==boolean.And || h.out==boolean.Or || h.out==boolean.Not)
    return theory_scratch_return(mark,r);
  ThmBody out=*get_thm(theory_node(h.out).definition);
  theory_require(out.out==h.out,"SAT template conclusion definition");
  /* Consume supplied facts inside the derivation, but preserve the argument
   * shapes of the conclusion. In weakening, extra may equal the falsified
   * literal: rewriting mask&extra to False here would lose the caller's mask.
   * Reuse only memo entries independent of supplied facts. */
  size_t kept=0;
  for (size_t i=0;i<in.used;++i) if (!in.memo[i].uses_fact) in.memo[kept++]=in.memo[i];
  in.used=kept;
  u=evaluate(&in,out.x); v=out.x==out.y ? u : evaluate(&in,out.y);
  r=sub1(theory_node(h.out).definition,u,v,r);
  return theory_scratch_return(mark,r);
}

Theorem sat_false_or(Theorem clause, Theorem left, Theorem right) {
  return sat_false_or_cached(clause,left,right,NULL);
}
void sat_packed_arguments(Symbol first,Symbol second,Symbol third,SatOrCache *cache,
                             Theorem *a,Theorem *b,Theorem *m) {
  SatOrCache temporary={0}; bool persistent=cache!=NULL;
  if (!cache) cache=&temporary;
  if (!cache->first) {
    cache->pair=term(boolean.Pair,first,second);
    cache->first=cache->pair==boolean.Pair ? boolean.pair1 : proof_app(boolean.P0,cache->pair,cache->pair);
    cache->second=cache->pair==boolean.Pair ? boolean.pair2 : proof_app(boolean.P1,cache->pair,cache->pair);
    if (persistent && cache->pair!=boolean.Pair) {
      theory_retain(cache->first); theory_retain(cache->second);
    }
  }
  theory_require(get_thm(cache->first)->out==first && get_thm(cache->second)->out==second,"cached projection endpoints");
  Theorem x=proof_app(X,cache->pair,third), y=proof_app(Y,cache->pair,third);
  *a=sub2(boolean.p0_unary,x,x,cache->first);
  *b=sub2(boolean.p1_unary,x,x,cache->second);
  *m=y;
}
void sat_or_cache_release(SatOrCache *cache) {
  if (cache->pair!=boolean.Pair) {
    theory_release(cache->first); theory_release(cache->second);
  }
  theory_release(cache->truth);
  *cache=(SatOrCache){0};
}
Theorem sat_false_or_cached(Theorem clause, Theorem left, Theorem right, SatOrCache *cache) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause), l=*get_thm(left), r=*get_thm(right);
  theory_require(c.f==boolean.Or && l.out==boolean.False && r.out==boolean.False &&
    l.f==boolean.And && r.f==boolean.And && l.x==r.x && l.y==c.x && r.y==c.y,"SAT false disjunction");
  Theorem a,b,y;
  sat_packed_arguments(c.x,c.y,l.x,cache,&a,&b,&y);
  Theorem u=sub2(distribute_left,y,a,left), v=sub2(distribute_right,y,b,right);
  Theorem zero=sub2(distribute,u,v,zero_or);
  Theorem either=sub2(distribute_either,a,b,clause);
  Theorem result=sub1(distribute_out,y,either,zero);
  return theory_scratch_return(mark,result);
}
/* Masked: ((m & (a | b)) & !b) = ((m & a) & !b).
 * Global: m & (!b & (a | b)) = ((m & a) & !b).
 * Each orientation directly consumes the available clause premise. */
static Theorem binary_derive(Symbol x,Symbol m,bool right,bool global) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=unary(boolean.P0,x),b=unary(boolean.P1,x),d=O(a,b);
  Symbol unit=right ? b : a, other=right ? a : b, neg=N(unit);
  Theorem inner=proof_equation(proof_instantiate3(boolean.distributive,neg,a,b));
  if (!global) inner=proof_trans(commute(d,neg),inner);
  Theorem zero=proof_trans(commute(neg,unit),
    proof_symm(proof_equation(proof_instantiate(boolean.complement,unit,Y))));
  inner=proof_trans(inner,proof_congruence(boolean.Or,
    right ? proof_refl(A(neg,a)) : zero,right ? zero : proof_refl(A(neg,b))));
  if (!right) inner=proof_trans(inner,bool_or_commutative(boolean.False,A(neg,other)));
  inner=proof_trans(inner,bool_or_false(A(neg,other)));
  inner=proof_trans(inner,commute(neg,other));
  Theorem result=proof_congruence(boolean.And,proof_refl(m),inner);
  if (!global) result=proof_trans(assoc(m,d,neg),result);
  result=proof_trans(result,proof_symm(assoc(m,other,neg)));
  return theory_scratch_return(mark,raw(result,boolean.And,A(m,other),neg));
}
static Theorem binary_right(Symbol x,Symbol m,Symbol unused) {
  (void)unused; return binary_derive(x,m,true,false);
}
static Theorem binary_left(Symbol x,Symbol m,Symbol unused) {
  (void)unused; return binary_derive(x,m,false,false);
}
static Theorem binary_global_right(Symbol x,Symbol m,Symbol unused) {
  (void)unused; return binary_derive(x,m,true,true);
}
static Theorem binary_global_left(Symbol x,Symbol m,Symbol unused) {
  (void)unused; return binary_derive(x,m,false,true);
}
static Theorem binary_absorption(ThmBody clause,Symbol mask,Theorem premise) {
  ThmBody p=*get_thm(premise);
  if (p.out==boolean.True && p.f==clause.out && p.x==X && p.y==Y) {
    Theorem identity=sat_and(mask,boolean.True),m=proof_refl(mask);
    premise=sub1(identity,m,proof_symm(premise),m);
  }
  p=*get_thm(premise);
  theory_require(p.out==mask && p.f==boolean.And && p.x==mask && p.y==clause.out,"binary clause absorption");
  return premise;
}
static Theorem binary_truth(Theorem clause,Theorem premise,SatOrCache *cache) {
  ThmBody c=*get_thm(clause);
  if (cache && cache->truth) return cache->truth;
  Theorem truth=sub1(clause,proof_refl(c.x),proof_refl(c.y),premise);
  if (cache) cache->truth=theory_retain(truth);
  return truth;
}
Theorem sat_conflict_binary(Theorem clause,Theorem left,Theorem right,Theorem premise,SatOrCache *cache) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause),l=*get_thm(left),r=*get_thm(right);
  theory_require(c.f==boolean.Or && l.out==boolean.False && r.out==boolean.False &&
    l.f==boolean.And && r.f==boolean.And && l.x==r.x && l.y==c.x && r.y==c.y,"binary conflicting literals");
  ThmBody p=*get_thm(premise);
  bool global=p.out==boolean.True && p.f==c.out && p.x==X && p.y==Y;
  if (!global) premise=binary_absorption(c,l.x,premise);
  Theorem a,b,m;
  sat_packed_arguments(c.x,c.y,l.x,cache,&a,&b,&m);
  Theorem u=sub2(distribute_left,m,a,left),v=sub2(distribute_right,m,b,right);
  Theorem zero=sub2(distribute,u,v,zero_or);
  Theorem actual=global ? binary_truth(clause,premise,cache) : clause;
  Theorem either=sub2(distribute_either,a,b,actual);
  if (global) premise=simple(boolean.identity,l.x);
  Theorem absorbed=sub2(distribute_out,m,either,premise);
  Symbol pair=get_thm(m)->x;
  Theorem result=sub2(absorbed,proof_refl(pair),proof_refl(l.x),zero);
  return theory_scratch_return(mark,result);
}
static Theorem duplicate_derive(Symbol mask,Symbol a,Symbol unused) {
  (void)unused;
  ScratchMark mark=theory_scratch_mark();
  Theorem inner=proof_congruence(boolean.And,proof_refl(mask),bool_or_idempotent(a));
  Theorem result=proof_congruence(boolean.And,inner,proof_refl(N(a)));
  Theorem zero=proof_equation(proof_instantiate(unit_block[0],mask,a));
  result=proof_trans(result,proof_symm(zero));
  return theory_scratch_return(mark,raw(proof_symm(result),boolean.And,A(mask,O(a,a)),N(a)));
}
static Theorem unit_false_at(Symbol mask,Theorem x) {
  if (!unit_false_diagonal || unit_mask!=mask) {
    if (!unit_false_diagonal) unit_false_diagonal=theory_reserve(1);
    Theorem scratch=theory_scratch_reserve(2);
    subst_const(boolean.false_constant,mask,mask,unit_false_diagonal,scratch);
    unit_mask=mask;
  }
  return sub2(boolean.false_constant,x,x,unit_false_diagonal);
}
Theorem sat_unit_duplicate(Theorem clause,Symbol mask,Theorem premise) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause);
  theory_require(c.f==boolean.Or && c.x==c.y,"duplicate binary literal");
  premise=binary_absorption(c,mask,premise);
  if (!duplicate_unit) {
    static const ProofRecipe recipe={"SAT duplicate binary unit",.arity=2,.derive=duplicate_derive};
    duplicate_unit=theory_keep(proof_recipe_template(&recipe));
  }
  ThmBody law=*get_thm(duplicate_unit);
  Theorem product=theory_node(law.x).definition;
  Theorem either=theory_node(get_thm(product)->y).definition;
  Theorem x=proof_app(X,mask,c.x),y=proof_app(Y,mask,c.x);
  Theorem disjunction=sub2(either,y,y,clause);
  Theorem absorbed=sub2(product,x,disjunction,premise);
  Theorem negative=sub2(theory_node(law.y).definition,y,y,sat_not(c.x));
  Theorem zero=unit_false_at(mask,x);
  return theory_scratch_return(mark,sub1(duplicate_unit,absorbed,negative,zero));
}
Theorem sat_unit_binary(Theorem clause,Theorem known,Theorem premise,bool right,SatOrCache *cache) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause),k=*get_thm(known);
  theory_require(c.f==boolean.Or && k.out==boolean.False && k.f==boolean.And &&
    k.y==(right ? c.x : c.y),"binary unit known literal");
  ThmBody p=*get_thm(premise);
  bool global=p.out==boolean.True && p.f==c.out && p.x==X && p.y==Y;
  Theorem *schema=global ? &binary_global[right] : &binary_unit[right];
  if (!global) premise=binary_absorption(c,k.x,premise);
  if (!*schema) {
    static const ProofRecipe left={"SAT binary unit left",.arity=2,.derive=binary_left};
    static const ProofRecipe second={"SAT binary unit right",.arity=2,.derive=binary_right};
    static const ProofRecipe global_left={"SAT global binary unit left",.arity=2,.derive=binary_global_left};
    static const ProofRecipe global_right={"SAT global binary unit right",.arity=2,.derive=binary_global_right};
    const ProofRecipe *recipe=global ? (right ? &global_right : &global_left) : (right ? &second : &left);
    *schema=theory_keep(proof_recipe_template(recipe));
  }
  ThmBody law=*get_thm(*schema);
  Theorem out=theory_node(law.out).definition;
  Theorem product=theory_node(global ? get_thm(out)->y : get_thm(out)->x).definition;
  Theorem either=theory_node(get_thm(product)->y).definition;
  Theorem a,b,m;
  sat_packed_arguments(c.x,c.y,k.x,cache,&a,&b,&m);
  Theorem other=sub2(theory_node(law.x).definition,m,right ? a : b,known);
  Theorem neg=sat_not(right ? c.y : c.x),unit=right ? b : a;
  Theorem negative=sub2(theory_node(law.y).definition,unit,unit,neg);
  Theorem zero=sat_and(boolean.False,get_thm(neg)->out);
  zero=sub2(*schema,other,negative,zero);
  if (global) {
    Theorem truth=binary_truth(clause,premise,cache);
    Theorem disjunction=sub2(either,a,b,truth);
    Theorem identity=simple(boolean.identity,get_thm(neg)->out);
    Theorem reduced=sub2(product,negative,disjunction,identity);
    Theorem result=sub1(out,m,reduced,zero);
    return theory_scratch_return(mark,result);
  }
  Theorem disjunction=sub2(either,a,b,clause);
  Theorem absorbed=sub2(product,m,disjunction,premise);
  Theorem result=sub1(out,absorbed,negative,zero);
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
/* Share the instantiation at (pair(mask,A),B).  The schemas say
 * mask&child = (mask&(A|B))&child; consume the parent's falsity once,
 * then reduce False&child separately for the two conclusions. */
Theorem sat_false_split_both(Theorem clause, Theorem parent) {
  Theorem results=theory_scratch_reserve(2);
  ScratchMark mark=theory_scratch_mark();
  ThmBody c=*get_thm(clause),p=*get_thm(parent);
  theory_require(c.f==boolean.Or && p.out==boolean.False &&
    p.f==boolean.And && p.y==c.out,"SAT split falsity");
  Theorem m,a,b;
  sat_packed_arguments(p.x,c.x,c.y,NULL,&m,&a,&b);
  Theorem outer=theory_node(get_thm(split[0])->x).definition;
  Theorem inner=theory_node(get_thm(outer)->y).definition;
  Theorem either=sub2(inner,a,b,clause),zero=sub2(outer,m,either,parent);
  for (unsigned side=0;side<2;++side) {
    Theorem child=side ? b : a;
    Theorem product=sat_and(boolean.False,side ? c.y : c.x);
    Theorem result=sub2(split[side],zero,child,product);
    Theorem out=theory_node(get_thm(split[side])->out).definition;
    theory_require(rule_substitute1(out,m,child,result,results+side),"SAT false children");
  }
  theory_scratch_reset(mark);
  return results;
}
Theorem sat_false_weaken(Theorem fact, Symbol extra) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(fact);
  theory_require(h.out==boolean.False && h.f==boolean.And,"SAT weaken falsity");
  if (extra==boolean.True) return fact;
  Theorem r=instance(weak,term(boolean.Pair,h.x,extra),h.y,&fact,1);
  return theory_scratch_return(mark,r);
}
Theorem sat_absorb_weaken(Theorem fact, Symbol extra) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(fact);
  theory_require(h.f==boolean.And && h.out==h.x,"SAT weaken absorption");
  if (extra==boolean.True) return fact;
  Theorem r=instance(weak,term(boolean.Pair,h.x,extra),h.y,&fact,1);
  return theory_scratch_return(mark,r);
}
Theorem sat_block(Symbol mask, Symbol literal, bool negated_first) {
  return instance(block[negated_first],mask,literal,NULL,0);
}
/* Return a proved literal=Not(atom,atom), following only projection aliases.
 * This lets a negative unit use the second schema without double negation. */
static Theorem negative_literal(Symbol literal) {
  if (literal==boolean.Not) return boolean.not_unary;
  Theorem definition=theory_node(literal).definition;
  if (!definition) return 0;
  ThmBody h=*get_thm(definition);
  if (h.f==boolean.Not && h.x==h.y) return definition;
  if (h.f!=X && h.f!=Y) return 0;
  Theorem inner=negative_literal(h.f==X ? h.x : h.y);
  if (!inner) return 0;
  Theorem alias=proof_equation(definition),argument=proof_refl(get_thm(inner)->x);
  return sub1(inner,argument,argument,alias);
}
Theorem sat_unit_global(Theorem absorption) {
  ThmBody h=*get_thm(absorption);
  theory_require(h.out==h.x && h.f==boolean.And,"SAT global unit absorption");
  ScratchMark mark=theory_scratch_mark();
  Theorem negative=negative_literal(h.y);
  bool reversed=negative!=0;
  Symbol argument=reversed ? get_thm(negative)->x : h.y;
  ThmBody law=*get_thm(unit_block[reversed]);
  Theorem x=proof_app(X,h.x,argument),y=proof_app(Y,h.x,argument);
  Theorem product,other;
  if (reversed) {
    Theorem definition=theory_node(law.x).definition;
    Symbol not_y=get_thm(definition)->y;
    negative=sub2(theory_node(not_y).definition,y,y,negative);
    product=sub2(definition,x,negative,absorption);
    other=y;
  } else {
    theory_require(law.x==boolean.And,"global unit schema product");
    product=absorption;
    other=sub2(theory_node(law.y).definition,y,y,sat_not(h.y));
  }
  /* All initial units share the CNF mask. Retain False=False(mask,mask)
   * once; adapting it to (mask,argument) then needs just a projection and SUB2.
   * The reserved slot may be overwritten when a caller changes masks. */
  Theorem zero=unit_false_at(h.x,x);
  return theory_scratch_return(mark,sub1(unit_block[reversed],product,other,zero));
}

Theorem sat_finish(Symbol cnf, Symbol clause, Theorem false_complement) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody law=*get_thm(finish);
  Theorem negated=theory_node(law.y).definition;
  Theorem product=theory_node(get_thm(negated)->x).definition;
  Theorem negative=theory_node(get_thm(product)->y).definition;
  Theorem x=proof_app(X,cnf,clause),y=proof_app(Y,cnf,clause);
  Theorem not_clause=sat_not(clause);
  ThmBody fact=*get_thm(false_complement);
  theory_require(fact.out==boolean.False && fact.f==boolean.And && fact.x==cnf &&
    fact.y==get_thm(not_clause)->out,"SAT finish falsity");
  Theorem n=sub2(negative,y,y,not_clause);
  Theorem zero=sub2(product,x,n,false_complement);
  Theorem truth=sub2(negated,zero,zero,theory_node(boolean.True).definition);
  /* Every descent level uses the same mask. Keep its right-identity instance
   * in one reusable slot rather than deriving it for each branch. */
  if (!finish_identity || finish_mask!=cnf) {
    if (!finish_identity) finish_identity=theory_reserve(1);
    Theorem a=proof_app(X,cnf,Y),t=proof_app(boolean.True,cnf,Y);
    theory_require(rule_substitute1(boolean.identity,a,t,a,finish_identity),"SAT finish mask identity");
    finish_mask=cnf;
  }
  Theorem result=sub2(finish,x,truth,finish_identity);
  return theory_scratch_return(mark,result);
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
