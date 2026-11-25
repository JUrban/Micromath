#include "scans.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include <stdlib.h>
/* All stored equations are kernel proofs. The cache owns a reference, and is
 * indexed only by scan expressions actually visited, including DAGs added
 * by later graphs. It is independent of the kernel's total symbol count.
 * Mode 0=empty, 1..4=cons labels, 5=normalization, 6=unary law.
 * Normalization preserves the Boolean skeleton, including false weights.
 * No recursive unfolding of
 * successor state bodies occurs at a cons transition. */
typedef struct {Symbol key;Theorem law[7];} ScanCache;
struct FourColorScanProofs {
  DefinitionState *s;FourColorScans *defs;
  Symbol norm,tail,empty,head,arg[7],selector[4],color[4];
  size_t cache_size,cache_capacity;
  ScanCache *cache;
  FourColorScanStats stats;
  Theorem bool_laws[5],colors[4][4];
};
static size_t cache_slot(ScanCache *cache,size_t capacity,Symbol key){
  uint64_t h=key;h^=h>>30;h*=UINT64_C(0xbf58476d1ce4e5b9);h^=h>>27;
  size_t i=h&(capacity-1);
  while(cache[i].key&&cache[i].key!=key)i=(i+1)&(capacity-1);
  return i;
}
static Theorem cache_get(FourColorScanProofs*p,Symbol node,unsigned mode){
  if(!p->cache_capacity)return 0;
  return p->cache[cache_slot(p->cache,p->cache_capacity,node+1)].law[mode];
}
static void cache_put(FourColorScanProofs*p,Symbol node,unsigned mode,Theorem t){
  if(p->cache_size>=p->cache_capacity/2){
    size_t n=p->cache_capacity?p->cache_capacity*2:128;
    theory_require(n>p->cache_capacity&&n<=SIZE_MAX/sizeof(ScanCache),"scan cache capacity");
    ScanCache *next=calloc(n,sizeof(*next));theory_require(next!=NULL,"scan proof cache");
    for(size_t i=0;i<p->cache_capacity;++i)if(p->cache[i].key)
      next[cache_slot(next,n,p->cache[i].key)]=p->cache[i];
    free(p->cache);p->cache=next;p->cache_capacity=n;
  }
  ScanCache *entry=&p->cache[cache_slot(p->cache,p->cache_capacity,node+1)];
  if(!entry->key){entry->key=node+1;++p->cache_size;}
  entry->law[mode]=t;
}
static Symbol out(Theorem t){return get_thm(t)->out;}
static Theorem chain(Theorem a,Theorem b) {
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem sub2(Theorem d,Theorem a,Theorem b,Theorem v) {
  Theorem t=theory_scratch_reserve(1);
  theory_require(rule_substitute2(d,a,b,v,t),"scan substitution");return t;
}
static Theorem opened(Symbol op,Symbol a,Symbol b) {
  ThmBody d=*get_thm(theory_node(op).definition);
  Theorem x=proof_template_substitute(d.x,a,b),y=d.x==d.y?x:proof_template_substitute(d.y,a,b);
  return proof_equation_symm(sub2(theory_node(op).definition,x,y,proof_app(d.f,out(x),out(y))));
}
static Theorem exact(Theorem t) {
  t=proof_equation(t);ThmBody d=*get_thm(theory_node(get_thm(t)->f).definition);
  theory_require(d.f==equality_axioms.Eq,"scan equation predicate");
  return eq_eliminate(proof_as_application(t,d.f,d.x,d.y));
}
static Theorem set_law(FourColorScanProofs *p,const char *name,Symbol a,Symbol b) {
  const DefinitionChallenge *c=set_theory_challenge(name);
  Symbol f=definition_require(p->s,&c->recipe);
  Theorem t=chain(proof_equation(require_set_theory_theorem(p->s,c)),opened(f,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem false_of_not(Theorem t) {
  t=proof_equation(t);Symbol n=get_thm(t)->f;
  ThmBody d=*get_thm(theory_node(n).definition);
  theory_require(d.f==boolean.Not,"negative proposition");
  Theorem v=chain(proof_diagonal_congruence(boolean.Not,t),
      proof_equation_symm(proof_instantiate(boolean.involution,d.x,d.x)));
  return chain(proof_symm(bool_evaluate(unary(boolean.Not,boolean.True))),v);
}
static Theorem under(Theorem t){return logic_from_truth(boolean.True,t);}
static Theorem use(Theorem t,Theorem premise) {
  ThmBody d=*get_thm(theory_node(get_thm(t)->f).definition);
  return bool_implication_transitive(fol_align_conclusion(premise,d.x),proof_as_application(t,boolean.Impl,d.x,d.y));
}
static void store(FourColorScanProofs *p,unsigned mode,Symbol node,Theorem law) {
  theory_require(!cache_get(p,node,mode),"scan cache insertion");
  ThmBody d=*get_thm(law);
  theory_require(d.f==node&&d.x==p->arg[mode]&&d.y==p->arg[mode],"scan cache endpoint");
  cache_put(p,node,mode,theory_retain(law));
}
static void equation(FourColorScanProofs *p,unsigned mode,Symbol node,Theorem eq) {
  eq=chain(fol_equal(unary(node,p->arg[mode]),get_thm(eq)->out),eq);
  Symbol target=mode==5?node:(node==p->tail&&mode?p->norm:get_thm(eq)->f);
  eq=chain(eq,fol_equal(get_thm(eq)->f,target));
  store(p,mode,node,proof_as_application(proof_symm(eq),node,p->arg[mode],p->arg[mode]));
}
/* Build the tiny ordinal equality table without integer arithmetic. Ordinal
 * successor is injective on all objects and is never zero. */
static Theorem color_equal(FourColorScanProofs *p,unsigned a,unsigned b) {
  Symbol ca=p->color[a],cb=p->color[b];
  if(a==b)return proof_equation(eq_reflexive(ca));
  if(a==3) return chain(color_equal(p,b,a),eq_symmetric_values(cb,ca));
  Symbol pa=a? p->color[a-1]:boolean.False;
  Theorem sa=a?proof_refl(ca):arithmetic_successor_zero(p->s);
  /* arithmetic_successor_zero has succ(0)=True. */
  if(b==3) {
    Theorem n=set_law(p,"successor-nonzero",pa,pa);
    Theorem same=proof_congruence(equality_axioms.Eq,sa,proof_refl(cb));
    n=chain(n,proof_diagonal_congruence(boolean.Not,same));
    return false_of_not(n);
  }
  Symbol pb=b?p->color[b-1]:boolean.False;
  Theorem sb=b?proof_refl(cb):arithmetic_successor_zero(p->s);
  Theorem law=set_law(p,"successor-injective",pa,pb);
  Symbol g=eq_value(ca,cb);
  Theorem premise=fol_rewrite(logic_assume(g),proof_symm(proof_congruence(equality_axioms.Eq,sa,sb)));
  Theorem smaller=use(law,premise);
  unsigned aa=a?a-1:3,bb=b?b-1:3;
  Theorem impossible=logic_rewrite(smaller,proof_symm(color_equal(p,aa,bb)));
  /* (g -> false) = !g; then Boolean involution removes the negation. */
  Theorem neg=chain(proof_equation(impossible),opened(boolean.Impl,g,boolean.False));
  neg=chain(neg,bool_or_false(unary(boolean.Not,g)));
  return false_of_not(neg);
}
static Theorem apply(FourColorScanProofs *p,Symbol node,unsigned mode) {
  ++p->stats.requests;
  Theorem cached=cache_get(p,node,mode);if(cached){++p->stats.hits;return cached;}
  ScratchMark mark=theory_scratch_mark();Symbol a=p->arg[mode];Theorem result;
  if(node<=Y||theory_node(node).constant)result=proof_app(node,a,a);
  else {
    Theorem def=theory_node(node).definition;theory_require(def!=0,"defined scan expression");
    ThmBody d=*get_thm(def);
    if(d.x==p->tail&&d.y==p->tail) {
      Theorem t=cache_get(p,p->tail,mode);
      if(mode==5)result=sub2(def,t,t,proof_app(d.f,p->tail,p->tail));
      else if(mode)result=sub2(def,t,t,apply(p,d.f,5));
      else result=sub2(def,t,t,apply(p,d.f,0));
    }else {
      theory_require(d.f==boolean.And||d.f==boolean.Or||d.f==boolean.Not,
          "scan compiler only expands Boolean skeletons");
      Theorem l=apply(p,d.x,mode),r;
      if(mode!=5&&d.f==boolean.And&&out(l)==boolean.False)
        r=proof_app(d.y,a,a); /* Rejected branch: do not evaluate its suffix. */
      else r=d.x==d.y?l:apply(p,d.y,mode);
      unsigned law=5;Symbol parameter=0;
      if(mode!=5&&d.f==boolean.And) {
        if(out(l)==boolean.False){law=0;parameter=out(r);}
        else if(out(l)==boolean.True){law=1;parameter=out(r);}
        else if(out(r)==boolean.False){law=2;parameter=out(l);}
      }else if(mode!=5&&d.f==boolean.Or) {
        if(out(r)==boolean.False){law=3;parameter=out(l);}
        else if(out(l)==boolean.False){law=4;parameter=out(r);}
      }
      Theorem v=law<5?proof_instantiate(p->bool_laws[law],parameter,parameter):
          proof_app(d.f,out(l),out(r));
      result=sub2(def,l,r,v);
    }
  }
  ++p->stats.applications;
  store(p,mode,node,result);
  return theory_scratch_return(mark,result);
}
/* Primitive interfaces are built once. Their consumers need neither graph
 * extensionality nor a context law for any generated count state. */
FourColorScanProofs *four_color_scan_proofs_begin(DefinitionState *s,FourColorScans *defs) {
  FourColorScanProofs *p=calloc(1,sizeof(*p));theory_require(p!=NULL,"scan proof arena");
  p->s=s;p->defs=defs;p->stats.states=four_color_count_size(defs);p->norm=require_to_list(s);p->tail=require_list_tail(s);
  p->empty=four_color_scan_empty(defs);p->head=four_color_scan_head(defs);
  p->arg[0]=boolean.False;p->arg[5]=p->norm;p->arg[6]=X;
  for(unsigned c=0;c<4;++c){p->arg[c+1]=four_color_scan_cons(defs,c);p->color[c]=four_color_scan_color(defs,c);p->selector[c]=four_color_scan_selector(defs,c);}
  proof_recipes_add_constructor(p->empty);proof_recipes_add_constructor(p->head);
  const char *names[]={"list-tail-cons","list-tail-empty","list-tail-normalized","list-cons-head","list-cons-length","list-cons-valid","to-list-identity","list-length-normalized"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)require_list_theorem(s,list_challenge(names[i]));
  ScratchMark mark=theory_scratch_mark();
  Theorem zero=proof_symm(bool_and_false(X));
  Theorem reverse=proof_equation(proof_instantiate(boolean.commutative,X,boolean.False));
  p->bool_laws[0]=theory_retain(proof_as_application(chain(zero,reverse),boolean.And,boolean.False,X));
  p->bool_laws[1]=theory_retain(proof_as_application(chain(proof_equation(boolean.identity),
      proof_equation(proof_instantiate(boolean.commutative,X,boolean.True))),boolean.And,boolean.True,X));
  p->bool_laws[2]=theory_retain(proof_as_application(zero,boolean.And,X,boolean.False));
  p->bool_laws[3]=theory_retain(proof_as_application(proof_symm(bool_or_false(X)),boolean.Or,X,boolean.False));
  p->bool_laws[4]=theory_retain(proof_as_application(chain(proof_symm(bool_or_false(X)),bool_or_commutative(X,boolean.False)),boolean.Or,boolean.False,X));
  Symbol length=require_list_length(s),at=require_graph_apply(s),cons=require_list_cons(s),succ=require_successor(s);
  Theorem table[4][4];for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)table[a][b]=p->colors[a][b]=theory_retain(color_equal(p,a,b));
  for(unsigned m=0;m<6;++m) {
    Symbol arg=p->arg[m];Theorem e,h=0,t;
    if(m==5) {
      e=chain(opened(p->empty,arg,arg),proof_congruence(equality_axioms.Eq,
        list_equation(s,"list-length-normalized",X,Y),proof_refl(boolean.False)));
      e=chain(e,proof_symm(opened(p->empty,X,X)));
      h=chain(opened(p->head,arg,arg),proof_congruence(at,
        list_equation(s,"to-list-idempotent",X,Y),proof_refl(boolean.False)));
      h=chain(h,proof_symm(opened(p->head,X,X)));
      t=list_equation(s,"list-tail-normalized",X,Y);
    }else if(!m) {
      e=chain(opened(p->empty,arg,arg),proof_congruence(equality_axioms.Eq,
        list_equation(s,"list-length-empty",X,Y),proof_refl(boolean.False)));
      e=chain(e,proof_symm(proof_equation(eq_reflexive(boolean.False))));
      t=list_equation(s,"list-tail-empty",X,Y);
    }else {
      unsigned c=m-1;Symbol color=p->color[c];
      Theorem ln=list_equation(s,"list-cons-length",color,X);
      Theorem natural=list_truth(s,"list-length-natural",X,Y);
      const DefinitionChallenge *nc=arithmetic_challenge("to-nat-identity");
      Symbol ns=definition_require(s,&nc->recipe);
      Theorem law=chain(proof_equation(require_arithmetic_theorem(s,nc)),opened(ns,X,Y));
      law=proof_equation(proof_template_instantiate(law,unary(length,X),Y));
      Theorem fixed=exact(logic_close(use(law,under(natural))));
      ln=chain(ln,opened(require_natural_successor(s),unary(length,X),unary(length,X)));
      ln=chain(ln,proof_diagonal_congruence(succ,fixed));
      Theorem nonzero=false_of_not(set_law(p,"successor-nonzero",unary(length,X),Y));
      e=chain(opened(p->empty,arg,arg),proof_congruence(equality_axioms.Eq,ln,proof_refl(boolean.False)));
      e=chain(e,proof_symm(nonzero));
      Symbol list=term(cons,color,X);
      const DefinitionChallenge *ic=list_challenge("to-list-identity");
      Symbol is=definition_require(s,&ic->recipe);
      Theorem id=chain(proof_equation(require_list_theorem(s,ic)),opened(is,X,Y));
      id=proof_equation(proof_template_instantiate(id,list,Y));
      Theorem norm=exact(logic_close(use(id,under(list_truth(s,"list-cons-valid",color,X)))));
      h=chain(opened(p->head,arg,arg),proof_congruence(at,norm,proof_refl(boolean.False)));
      h=chain(h,list_equation(s,"list-cons-head",color,X));
      t=list_equation(s,"list-tail-cons",color,X);
    }
    equation(p,m,p->empty,e);equation(p,m,p->tail,t);
    for(unsigned c=0;c<4;++c) {
      Theorem d=opened(p->selector[c],arg,arg),v;
      if(!m) {
        ThmBody body=*get_thm(theory_node(get_thm(d)->f).definition);
        Theorem no=chain(proof_diagonal_congruence(boolean.Not,e),bool_evaluate(unary(boolean.Not,boolean.True)));
        v=proof_congruence(boolean.And,no,proof_refl(body.y));
        v=chain(v,chain(proof_equation(proof_instantiate(boolean.commutative,boolean.False,body.y)),bool_and_false(body.y)));
      }else {
        Theorem test=proof_congruence(equality_axioms.Eq,h,proof_refl(p->color[c]));
        if(m<5)test=chain(test,proof_symm(table[m-1][c]));
        v=proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,e),test);
        if(m<5)v=chain(v,bool_evaluate(get_thm(v)->f));
      }
      v=chain(d,v);
      if(m==5)v=chain(v,proof_symm(opened(p->selector[c],X,X)));
      equation(p,m,p->selector[c],v);
    }
  }
  theory_scratch_reset(mark);return p;
}
/* Public DAG applications are borrowed cache handles, including the first
 * request. Returning the temporary apply result would make a caller's saved
 * handle expire when its surrounding scratch scope closes. */
static Theorem cached_application(FourColorScanProofs*p,Symbol s,unsigned mode){
  ScratchMark mark=theory_scratch_mark();(void)apply(p,s,mode);
  Theorem t=cache_get(p,s,mode);theory_require(t!=0,"cached scan application");
  theory_scratch_reset(mark);return t;
}
Theorem four_color_scan_empty_law(FourColorScanProofs*p,Symbol s){return cached_application(p,s,0);}
Theorem four_color_scan_cons_law(FourColorScanProofs*p,Symbol s,unsigned c){theory_require(c<4,"scan color");return cached_application(p,s,c+1);}
Theorem four_color_scan_normalized_law(FourColorScanProofs*p,Symbol s){Theorem t=cached_application(p,s,5);theory_require(out(t)==s,"normalized scan result");return t;}
Theorem four_color_scan_unary_law(FourColorScanProofs*p,Symbol s){
  Theorem cached=cache_get(p,s,6);if(cached)return cached;
  ScratchMark mark=theory_scratch_mark();
  Theorem norm=four_color_scan_normalized_law(p,s),u=fol_prove_unary(p->norm);
  store(p,6,s,sub2(norm,u,u,norm));theory_scratch_reset(mark);return cache_get(p,s,6);
}
Theorem four_color_count_empty(FourColorScanProofs *p,unsigned i) {
  FourColorCount s=four_color_count_view(p->defs,i);return apply(p,s.symbol,0);
}
Theorem four_color_count_cons(FourColorScanProofs *p,unsigned i,unsigned c) {
  theory_require(c<4,"count color");FourColorCount s=four_color_count_view(p->defs,i);
  Theorem t=apply(p,s.symbol,c+1);FourColorCount next=four_color_count_view(p->defs,s.next[c]);
  theory_require(out(t)==next.symbol,"proved count successor");return t;
}
FourColorScanStats four_color_scan_stats(const FourColorScanProofs *p){return p->stats;}
Theorem four_color_scan_color_equal(FourColorScanProofs*p,unsigned a,unsigned b){theory_require(a<4&&b<4,"color equality index");return p->colors[a][b];}
void four_color_scan_proofs_end(FourColorScanProofs *p) {
  if(p){for(unsigned a=0;a<4;++a)for(unsigned b=0;b<4;++b)theory_release(p->colors[a][b]);for(unsigned i=0;i<5;++i)theory_release(p->bool_laws[i]);
    for(size_t i=0;i<p->cache_capacity;++i)if(p->cache[i].key)for(unsigned m=0;m<7;++m)theory_release(p->cache[i].law[m]);
    free(p->cache);free(p);}
}
