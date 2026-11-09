#include <string.h>
#include "prover/logic/signed.h"
#include "prover/core/recipes.h"

static Symbol operators[3]; /* difference, reverse implication, NAND */
static TheoryRoots *roots;
static Theorem joins[4],units[4][2],splits[4][2],blocks[2],weakens[2][2],finishes[2],refutation;
static Theorem parents[2],chains[2];
static Theorem identity_law,identities[2];
static Symbol identity_masks[2];
static Theorem mask_identity(Symbol mask,bool negative);
static Symbol A(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol O(Symbol a,Symbol b) { return term(boolean.Or,a,b); }
static Symbol N(Symbol a) { return unary(boolean.Not,a); }
static Theorem eq(Theorem t) { return proof_equation(t); }
static Theorem refl(Symbol a) { return proof_refl(a); }
static Theorem def(Symbol a) { return theory_node(a).definition; }
static Theorem sub1(Theorem t,Theorem a,Theorem b,Theorem out) {
  Theorem r=theory_scratch_reserve(1);
  theory_require(rule_substitute1(t,a,b,out,r),"signed SAT SUB1"); return r;
}
static Theorem sub2(Theorem t,Theorem a,Theorem b,Theorem out) {
  Theorem r=theory_scratch_reserve(1);
  theory_require(rule_substitute2(t,a,b,out,r),"signed SAT SUB2"); return r;
}
void signed_packed_arguments(Symbol first,Symbol second,Symbol third,SignedPacking *cache,
                             Theorem *a,Theorem *b,Theorem *m) {
  SignedPacking temporary={0}; bool persistent=cache!=NULL;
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
void signed_packing_release(SignedPacking *cache) {
  if (cache->pair!=boolean.Pair) {
    theory_release(cache->first); theory_release(cache->second);
  }
  theory_release(cache->truth);
  *cache=(SignedPacking){0};
}
static Theorem assoc(Symbol a,Symbol b,Symbol c) {
  return eq(proof_instantiate3(boolean.associative,a,b,c));
}
static Theorem commute(Symbol a,Symbol b) {
  return eq(proof_instantiate(boolean.commutative,a,b));
}
static Theorem congr(Theorem a,Theorem b) { return proof_congruence(boolean.And,a,b); }
static Theorem not_congr(Theorem a) { return proof_congruence(boolean.Not,a,a); }
static Theorem raw(Theorem t,Symbol f,Symbol a,Symbol b) { return proof_as_application(t,f,a,b); }
static void symbols(void) {
  if (operators[0]) return;
  Symbol ny=N(Y);
  operators[0]=term(boolean.And,X,ny);
  operators[1]=term(boolean.Or,X,ny);
  operators[2]=term(boolean.Or,boolean.Not,ny);
  roots=theory_roots(operators,3);
}
Symbol signed_filter(bool negative) { symbols(); return negative ? operators[0] : boolean.And; }
Symbol signed_operator(unsigned signs) {
  symbols(); theory_require(signs<4,"signed clause polarity");
  return signs==0 ? boolean.Or : signs==1 ? boolean.Impl : operators[signs-1];
}
static Symbol F(bool neg,Symbol m,Symbol a) { return term(signed_filter(neg),m,a); }
static Symbol L(bool neg,Symbol a) { return neg ? N(a) : a; }
static Theorem expand_filter(bool neg,Symbol m,Symbol a) {
  return neg ? proof_expand(signed_filter(true),m,a) : refl(A(m,a));
}
Theorem signed_expand(unsigned signs,Symbol a,Symbol b) {
  return signs ? proof_expand(signed_operator(signs),a,b) : refl(O(a,b));
}
Theorem signed_import(unsigned signs,Theorem clause,Symbol a,Symbol b) {
  if (!signs) return clause;
  ScratchMark mark=theory_scratch_mark(); ThmBody c=*get_thm(clause);
  Theorem op=def(signed_operator(signs)); ThmBody h=*get_thm(op);
  Theorem x=proof_app(X,a,b),y=proof_app(Y,a,b),u=x,v=y;
  if (signs&1) u=sub2(boolean.not_unary,x,x,def(c.x));
  if (signs&2) v=sub2(def(h.y),y,y,def(c.y));
  return theory_scratch_return(mark,sub2(op,u,v,clause));
}
/* The following algebra is used only to prove shared templates. The actual
 * clause traversal below uses direct kernel substitutions, not normalization. */
static bool product(Symbol s,Symbol *a,Symbol *b) {
  if (s==boolean.And) { *a=X; *b=Y; return true; }
  Theorem d=def(s); if (!d) return false;
  ThmBody h=*get_thm(d); if (h.f!=boolean.And) return false;
  *a=h.x; *b=h.y; return true;
}
static Symbol atom(Symbol s,bool *neg) {
  *neg=false;
  Theorem d=def(s);
  if (s==boolean.Not) { *neg=true; return X; }
  if (d) { ThmBody h=*get_thm(d); if (h.f==boolean.Not && h.x==h.y) { *neg=true; return h.x; } }
  return s;
}
static Theorem insert_factor(Symbol a,Symbol b) {
  if (b==boolean.False) return bool_and_false(a);
  if (b==boolean.True) return proof_equation_symm(proof_instantiate(boolean.identity,a,Y));
  if (a==boolean.False) return proof_trans(commute(a,b),bool_and_false(b));
  if (a==boolean.True) return proof_trans(commute(a,b),proof_equation_symm(proof_instantiate(boolean.identity,b,Y)));
  Symbol head,tail; bool chain=product(b,&head,&tail); if (!chain) head=b;
  bool an,bn; Symbol aa=atom(a,&an),bb=atom(head,&bn);
  if (aa==bb) {
    Theorem reduce;
    if (an==bn) reduce=bool_and_idempotent(a);
    else {
      reduce=proof_equation_symm(proof_instantiate(boolean.complement,aa,Y));
      if (an) reduce=proof_trans(commute(a,head),reduce);
    }
    if (!chain) return reduce;
    Theorem r=proof_symm(assoc(a,head,tail));
    r=proof_trans(r,congr(reduce,refl(tail)));
    if (an!=bn) r=proof_trans(r,proof_trans(commute(boolean.False,tail),bool_and_false(tail)));
    return r;
  }
  if (aa<bb) return refl(A(a,b));
  if (!chain) return commute(a,b);
  Theorem r=proof_symm(assoc(a,head,tail));
  r=proof_trans(r,congr(commute(a,head),refl(tail)));
  r=proof_trans(r,assoc(head,a,tail));
  return proof_trans(r,congr(refl(head),insert_factor(a,tail)));
}
static Theorem merge_products(Symbol a,Symbol b) {
  Symbol head,tail;
  if (!product(a,&head,&tail)) return insert_factor(a,b);
  Theorem r=assoc(head,tail,b), inner=merge_products(tail,b);
  r=proof_trans(r,congr(refl(head),inner));
  return proof_trans(r,insert_factor(head,get_thm(inner)->f));
}
static Theorem normalize_product(Symbol s) {
  Symbol a,b; if (!product(s,&a,&b)) return refl(s);
  Theorem left=normalize_product(a),right=normalize_product(b);
  Theorem r=congr(left,right);
  return proof_trans(r,merge_products(get_thm(left)->f,get_thm(right)->f));
}
static Theorem same_product(Symbol a,Symbol b) {
  Theorem l=normalize_product(a),r=normalize_product(b);
  theory_require(get_thm(l)->f==get_thm(r)->f,"signed template product normalization");
  return proof_trans(l,proof_symm(r));
}
/* Diff(m,G) = m & (!literal_a & !literal_b). */
static Theorem excluded(unsigned signs,Symbol m,Symbol a,Symbol b) {
  Symbol g=term(signed_operator(signs),a,b),la=L(signs&1,a),lb=L(signs&2,b);
  Theorem inner=proof_trans(not_congr(signed_expand(signs,a,b)),bool_not_or(la,lb));
  Theorem na=(signs&1) ? proof_equation_symm(proof_instantiate(boolean.involution,a,Y)) : refl(N(a));
  Theorem nb=(signs&2) ? proof_equation_symm(proof_instantiate(boolean.involution,b,Y)) : refl(N(b));
  inner=proof_trans(inner,congr(na,nb));
  return proof_trans(expand_filter(true,m,g),congr(refl(m),inner));
}
/* Expand a nested pair of filters to (m & literal_a) & literal_b. */
static Theorem nested(bool first,bool second,Symbol m,Symbol a,Symbol b) {
  Theorem r=expand_filter(second,F(first,m,a),b);
  return proof_trans(r,congr(expand_filter(first,m,a),refl(L(second,b))));
}
static Theorem join_derive(Symbol signs,Symbol x,Symbol m,Symbol unused) {
  (void)unused; Symbol a=unary(boolean.P0,x),b=unary(boolean.P1,x);
  bool na=!(signs&1),nb=!(signs&2);
  Theorem r=excluded(signs,m,a,b);
  r=proof_trans(r,proof_symm(assoc(m,L(na,a),L(nb,b))));
  r=proof_trans(r,proof_symm(nested(na,nb,m,a,b)));
  return raw(r,signed_filter(nb),F(na,m,a),b);
}
/* G & !literal_a = !literal_a & literal_b. */
static Theorem restrict_clause(unsigned signs,Symbol a,Symbol b,bool right) {
  Symbol la=L(signs&1,a),lb=L(signs&2,b),known=right ? la : lb;
  Symbol unit=right ? lb : la,other=right ? a : b;
  bool negative=right ? (signs&1)!=0 : (signs&2)!=0;
  Symbol neg=L(!negative,other);
  Theorem r=congr(signed_expand(signs,a,b),refl(neg));
  if (!right) r=proof_trans(r,congr(bool_or_commutative(la,lb),refl(neg)));
  r=proof_trans(r,commute(O(known,unit),neg));
  r=proof_trans(r,eq(proof_instantiate3(boolean.distributive,neg,known,unit)));
  Theorem zero=same_product(A(neg,known),boolean.False);
  r=proof_trans(r,proof_congruence(boolean.Or,zero,refl(A(neg,unit))));
  r=proof_trans(r,bool_or_commutative(boolean.False,A(neg,unit)));
  r=proof_trans(r,bool_or_false(A(neg,unit)));
  return r;
}
static Theorem unit_derive(Symbol parameter,Symbol x,Symbol m,Symbol unused) {
  (void)unused; unsigned signs=parameter/2; bool right=parameter%2;
  Symbol a=unary(boolean.P0,x),b=unary(boolean.P1,x),known=right ? a : b,unit=right ? b : a;
  bool nk=!(signs&(right ? 1 : 2)),nu=(signs&(right ? 2 : 1))!=0;
  Symbol g=term(signed_operator(signs),a,b),ng=L(nk,known),ul=L(nu,unit);
  Theorem r=expand_filter(nk,A(m,g),known);
  r=proof_trans(r,assoc(m,g,ng));
  r=proof_trans(r,congr(refl(m),restrict_clause(signs,a,b,right)));
  r=proof_trans(r,proof_symm(assoc(m,ng,ul)));
  r=proof_trans(r,proof_symm(nested(nk,nu,m,known,unit)));
  return raw(proof_symm(r),signed_filter(nk),A(m,g),known);
}
static Theorem split_derive(Symbol parameter,Symbol x,Symbol m,Symbol unused) {
  (void)unused; unsigned signs=parameter/2; bool right=parameter%2;
  Symbol a=unary(boolean.P0,x),b=unary(boolean.P1,x),v=right ? b : a;
  bool neg=!(signs&(right ? 2 : 1));
  Symbol g=term(signed_operator(signs),a,b),out=F(true,m,g);
  Theorem expanded=excluded(signs,m,a,b),r=expand_filter(neg,out,v);
  r=proof_trans(r,congr(expanded,refl(L(neg,v))));
  r=proof_trans(r,same_product(get_thm(r)->f,get_thm(expanded)->f));
  r=proof_trans(r,proof_symm(expanded));
  return raw(proof_symm(r),signed_filter(neg),out,v);
}
static Theorem block_derive(Symbol negative,Symbol m,Symbol a,Symbol unused) {
  (void)unused; Symbol p=F(negative,m,a);
  Theorem r=nested(negative,negative,m,a,a),e=expand_filter(negative,m,a);
  r=proof_trans(r,same_product(get_thm(r)->f,get_thm(e)->f));
  return raw(proof_symm(proof_trans(r,proof_symm(e))),signed_filter(negative),p,a);
}
static Theorem weaken_derive(Symbol parameter,Symbol x,Symbol a,Symbol unused) {
  (void)unused; bool nf=parameter&1,nm=parameter&2;
  Symbol m=unary(boolean.P0,x),extra=unary(boolean.P1,x);
  Theorem l=nested(nm,nf,m,extra,a),r=nested(nf,nm,m,a,extra);
  Theorem t=proof_trans(l,same_product(get_thm(l)->f,get_thm(r)->f));
  return raw(proof_trans(t,proof_symm(r)),signed_filter(nm),F(nf,m,a),extra);
}
static Theorem parent_derive(Symbol negative,Symbol m,Symbol a,Symbol unused) {
  (void)unused;Symbol p=F(negative,m,a);
  Theorem expanded=expand_filter(negative,m,a);
  Theorem r=congr(expanded,refl(m));
  r=proof_trans(r,same_product(get_thm(r)->f,get_thm(expanded)->f));
  return raw(proof_symm(proof_trans(r,proof_symm(expanded))),boolean.And,p,m);
}
static Theorem chain_derive(Symbol negative,Symbol pair,Symbol a,Symbol unused) {
  (void)unused;Symbol n=unary(boolean.P0,pair),m=unary(boolean.P1,pair);
  Symbol out=A(n,F(negative,m,a));
  Theorem expanded=congr(refl(n),expand_filter(negative,m,a));
  Theorem r=expand_filter(negative,out,a);
  r=proof_trans(r,congr(expanded,refl(L(negative,a))));
  r=proof_trans(r,same_product(get_thm(r)->f,get_thm(expanded)->f));
  return raw(proof_symm(proof_trans(r,proof_symm(expanded))),signed_filter(negative),out,a);
}
static Theorem finish_derive(Symbol negative,Symbol m,Symbol a,Symbol unused) {
  (void)unused; bool other=!negative; Symbol u=F(other,m,a),lit=L(other,a);
  Theorem r=expand_filter(true,m,u),inner=not_congr(expand_filter(other,m,a));
  inner=proof_trans(inner,bool_not_and(m,lit));
  Theorem nlit=other ? proof_equation_symm(proof_instantiate(boolean.involution,a,Y)) : refl(N(a));
  inner=proof_trans(inner,proof_congruence(boolean.Or,refl(N(m)),nlit));
  r=proof_trans(r,congr(refl(m),inner));
  r=proof_trans(r,eq(proof_instantiate3(boolean.distributive,m,N(m),L(negative,a))));
  r=proof_trans(r,proof_congruence(boolean.Or,same_product(A(m,N(m)),boolean.False),refl(A(m,L(negative,a)))));
  r=proof_trans(r,bool_or_commutative(boolean.False,A(m,L(negative,a))));
  r=proof_trans(r,bool_or_false(A(m,L(negative,a))));
  r=proof_trans(r,proof_symm(expand_filter(negative,m,a)));
  return raw(proof_symm(r),signed_filter(true),m,u);
}
static Theorem refute_derive(Symbol m,Symbol a,Symbol unused) {
  (void)unused; Theorem r=nested(false,true,m,a,a);
  r=proof_trans(r,same_product(get_thm(r)->f,boolean.False));
  return raw(proof_symm(r),signed_filter(true),A(m,a),a);
}
static Theorem schema(Theorem *saved,const char *name,unsigned parameter,unsigned arity,
                       Theorem (*derive)(Symbol,Symbol,Symbol,Symbol)) {
  if (!*saved) {
    ProofRecipe r={.name=name,.arity=arity,.derive_for=derive,.parameter=parameter};
    *saved=theory_retain(proof_recipe_template(&r));
  }
  return *saved;
}
Theorem signed_join(unsigned signs,Theorem clause,Theorem left,Theorem right,SignedPacking *cache) {
  ScratchMark mark=theory_scratch_mark(); ThmBody c=*get_thm(clause),l=*get_thm(left);
  Theorem law=schema(joins+signs,"signed SAT false join",signs,2,join_derive);
  ThmBody h=*get_thm(law); Theorem a,b,m;
  signed_packed_arguments(c.x,c.y,l.out,cache,&a,&b,&m);
  Theorem u=sub2(def(h.x),m,a,left),v=sub2(law,u,b,right);
  ThmBody out=*get_thm(def(h.out));
  Theorem either=sub2(def(out.y),a,b,clause);
  return theory_scratch_return(mark,sub1(def(h.out),m,either,v));
}
Theorem signed_unit(unsigned signs,Theorem clause,Theorem known,Theorem premise,bool right,SignedPacking *cache) {
  theory_require(cache!=NULL,"signed clause cache");
  ScratchMark mark=theory_scratch_mark(); ThmBody c=*get_thm(clause),p=*get_thm(premise);
  bool global=p.out==boolean.True && p.f==c.out && p.x==X && p.y==Y;
  Symbol mask=get_thm(known)->out;
  Theorem law=schema(&units[signs][right],"signed SAT unit",2*signs+right,2,unit_derive);
  ThmBody h=*get_thm(law),product=*get_thm(def(h.x)),out=*get_thm(def(h.out));
  Theorem a,b,m; signed_packed_arguments(c.x,c.y,mask,cache,&a,&b,&m);
  Theorem actual=clause;
  if (global) {
    if (!cache->truth) cache->truth=theory_retain(sub1(clause,refl(c.x),refl(c.y),premise));
    actual=cache->truth;
    premise=mask_identity(mask,false);
  }
  Theorem either=sub2(def(product.y),a,b,actual);
  Theorem absorbed=sub2(def(h.x),m,either,premise);
  Theorem result=sub2(law,absorbed,right ? a : b,known);
  Theorem other=sub2(def(out.x),m,right ? a : b,known);
  return theory_scratch_return(mark,sub1(def(h.out),other,right ? b : a,result));
}
void signed_split(unsigned signs,Theorem clause,Theorem parent,SignedPacking *cache,Theorem children[2]) {
  ScratchMark mark=theory_scratch_mark(); ThmBody c=*get_thm(clause),p=*get_thm(parent);
  Theorem laws[2];
  for (unsigned i=0;i<2;++i) laws[i]=schema(&splits[signs][i],"signed SAT assumptions",2*signs+i,2,split_derive);
  ThmBody out=*get_thm(def(get_thm(laws[0])->out));
  Theorem a,b,m; signed_packed_arguments(c.x,c.y,p.out,cache,&a,&b,&m);
  Theorem either=sub2(def(out.y),a,b,clause),value=sub2(def(get_thm(laws[0])->out),m,either,parent);
  children[0]=sub1(laws[0],value,a,value); children[1]=sub1(laws[1],value,b,value);
  theory_scratch_return_many(mark,2,children);
}
Theorem signed_block(Theorem mask) {
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(mask); bool neg=h.f==signed_filter(true);
  Theorem law=schema(&blocks[neg],"signed SAT mask",neg,2,block_derive);
  Theorem y=proof_app(Y,h.x,h.y);
  return theory_scratch_return(mark,sub1(law,mask,y,mask));
}
Theorem signed_weaken(Theorem fact,Theorem mask) {
  if (!mask) return fact;
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(fact),p=*get_thm(mask);
  theory_require(h.out==p.x,"signed weakening mask");
  bool nf=h.f==signed_filter(true),nm=p.f==signed_filter(true);
  Theorem law=schema(&weakens[nf][nm],"signed SAT weakening",nf+2*nm,2,weaken_derive);
  ThmBody l=*get_thm(law),out=*get_thm(def(l.out));
  Theorem m,e,a; signed_packed_arguments(p.x,p.y,h.y,NULL,&m,&e,&a);
  Theorem inner=sub2(def(l.x),m,a,fact),r=sub2(law,inner,e,mask);
  Theorem newmask=sub2(def(out.x),m,e,mask);
  return theory_scratch_return(mark,sub1(def(l.out),newmask,a,r));
}
Theorem signed_parent(Theorem mask) {
  ScratchMark mark=theory_scratch_mark();ThmBody h=*get_thm(mask);
  bool negative=h.f==signed_filter(true);
  theory_require(h.f==signed_filter(negative),"signed parent filter");
  Theorem law=schema(&parents[negative],"signed guard parent",negative,2,parent_derive);
  Theorem result=sub1(law,mask,proof_app(X,h.x,h.y),mask);
  return theory_scratch_return(mark,result);
}
Theorem signed_chain(Theorem inclusion,Theorem fact) {
  ScratchMark mark=theory_scratch_mark();ThmBody h=*get_thm(fact),p=*get_thm(inclusion);
  bool negative=h.f==signed_filter(true);
  theory_require(p.out==p.x && p.f==boolean.And && p.y==h.out && h.out==h.x &&
                 h.f==signed_filter(negative),"signed guard inclusion");
  Theorem law=schema(&chains[negative],"signed guard transport",negative,2,chain_derive);
  ThmBody outer=*get_thm(def(get_thm(law)->out));
  Theorem n,m,a;signed_packed_arguments(p.x,p.y,h.y,NULL,&n,&m,&a);
  Theorem inner=sub2(def(outer.y),m,a,fact),out=sub2(def(get_thm(law)->out),n,inner,inclusion);
  return theory_scratch_return(mark,sub1(law,out,a,out));
}
static Theorem identity_derive(Symbol m,Symbol unused,Symbol unused2) {
  (void)unused; (void)unused2;
  Theorem r=expand_filter(true,m,boolean.False),nf=eq(theory_node(boolean.True).definition);
  r=proof_trans(r,congr(refl(m),proof_symm(nf)));
  Theorem id=proof_instantiate(boolean.identity,m,Y);
  r=proof_trans(r,proof_equation_symm(id));
  return raw(proof_symm(r),signed_filter(true),m,boolean.False);
}
static Theorem mask_identity(Symbol m,bool negative) {
  if (identities[negative] && identity_masks[negative]==m) return identities[negative];
  if (negative && !identity_law) {
    static const ProofRecipe r={.name="signed SAT false identity",.arity=1,.derive=identity_derive};
    identity_law=theory_retain(proof_recipe_template(&r));
  }
  Theorem value=theory_retain(proof_instantiate(negative ? identity_law : boolean.identity,m,Y));
  theory_release(identities[negative]); identities[negative]=value; identity_masks[negative]=m;
  return value;
}
Theorem signed_false(Symbol mask) { return mask_identity(mask,true); }
Theorem signed_truth(Symbol mask,Theorem truth) {
  ScratchMark mark=theory_scratch_mark();
  Theorem id=mask_identity(mask,false),m=refl(mask),r=sub1(id,m,proof_symm(truth),m);
  return theory_scratch_return(mark,r);
}
Theorem signed_finish(Symbol mask,Symbol value,bool negative,Theorem zero) {
  ScratchMark mark=theory_scratch_mark(); Theorem id=mask_identity(mask,true);
  Theorem law=schema(&finishes[negative],"signed SAT close RUP",negative,2,finish_derive);
  Theorem x=proof_app(X,mask,value);
  return theory_scratch_return(mark,sub2(law,x,zero,id));
}
Theorem signed_refute(Theorem positive,Theorem negative) {
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(positive);
  if (!refutation) {
    static const ProofRecipe r={.name="signed SAT contradiction",.arity=2,.derive=refute_derive};
    refutation=theory_retain(proof_recipe_template(&r));
  }
  Theorem y=proof_app(Y,h.out,h.y);
  Theorem result=sub2(refutation,positive,y,negative);
  Theorem zero=proof_app(boolean.False,h.out,h.y);
  result=sub2(result,refl(h.out),refl(h.y),zero);
  return theory_scratch_return(mark,result);
}
Theorem signed_negative_unit(Theorem fact,Theorem negation) {
  /* Only at imported unit-clause boundaries: replace !A with signed A. */
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(fact),n=*get_thm(negation);
  /* A source variable may be a named alias (e.g. rounded SMT Bool input).
   * sat_not can simplify its body while the imported literal retains its
   * original name. Bridge that exact equality at this boundary. */
  if (h.y!=n.out) fact=proof_rewrite_arguments(fact,refl(h.x),proof_equation_symm(negation));
  Theorem law=def(signed_filter(true)); ThmBody d=*get_thm(law);
  Theorem x=proof_app(X,h.out,n.x),y=proof_app(Y,h.out,n.x);
  Theorem value=sub2(def(d.y),y,y,negation);
  Theorem r=sub2(law,x,value,fact);
  return theory_scratch_return(mark,r);
}
Theorem signed_exfalso(Theorem zero,Symbol value,bool negative) {
  ScratchMark mark=theory_scratch_mark();
  Theorem r=expand_filter(negative,boolean.False,value);
  Symbol v=L(negative,value);
  r=proof_trans(r,proof_trans(commute(boolean.False,v),bool_and_false(v)));
  r=raw(proof_symm(r),signed_filter(negative),boolean.False,value);
  Theorem inverse=proof_symm(zero);
  return theory_scratch_return(mark,sub1(r,inverse,refl(value),inverse));
}
void signed_begin(void) {
  memset(operators,0,sizeof(operators)); roots=NULL;
  memset(joins,0,sizeof(joins)); memset(units,0,sizeof(units)); memset(splits,0,sizeof(splits));
  memset(blocks,0,sizeof(blocks)); memset(weakens,0,sizeof(weakens)); memset(finishes,0,sizeof(finishes));
  memset(parents,0,sizeof(parents));memset(chains,0,sizeof(chains));
  refutation=identity_law=0;
  memset(identities,0,sizeof(identities)); memset(identity_masks,0,sizeof(identity_masks));
}
void signed_prepare(void) {
  ScratchMark mark=theory_scratch_mark(); symbols();
  for (unsigned i=0;i<4;++i) {
    schema(joins+i,"signed SAT false join",i,2,join_derive);
    for (unsigned j=0;j<2;++j) {
      schema(&units[i][j],"signed SAT unit",2*i+j,2,unit_derive);
      schema(&splits[i][j],"signed SAT assumptions",2*i+j,2,split_derive);
    }
  }
  for (unsigned i=0;i<2;++i) {
    schema(blocks+i,"signed SAT mask",i,2,block_derive);
    schema(finishes+i,"signed SAT close RUP",i,2,finish_derive);
    for (unsigned j=0;j<2;++j) schema(&weakens[i][j],"signed SAT weakening",i+2*j,2,weaken_derive);
  }
  static const ProofRecipe refute={.name="signed SAT contradiction",.arity=2,.derive=refute_derive};
  static const ProofRecipe id={.name="signed SAT false identity",.arity=1,.derive=identity_derive};
  refutation=theory_retain(proof_recipe_template(&refute));
  identity_law=theory_retain(proof_recipe_template(&id));
  theory_scratch_reset(mark);
}
void signed_end(void) {
  for(unsigned i=0;i<2;++i){theory_release(parents[i]);theory_release(chains[i]);}
  for (unsigned i=0;i<4;++i) { theory_release(joins[i]); for (unsigned j=0;j<2;++j) { theory_release(units[i][j]); theory_release(splits[i][j]); } }
  for (unsigned i=0;i<2;++i) { theory_release(blocks[i]); theory_release(finishes[i]); for (unsigned j=0;j<2;++j) theory_release(weakens[i][j]); }
  theory_release(refutation);
  theory_release(identity_law); theory_release(identities[0]); theory_release(identities[1]);
  if (roots) theory_roots_end(roots);
  signed_begin(); /* Released handles must not survive into another SAT session. */
}
