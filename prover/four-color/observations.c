#include "observations.h"
#include "prover/core/setup.h"
#include "prover/logic/fol.h"
#include <stdlib.h>
enum { OBSERVER_MODES = 6, OBSERVER_PAGE_SIZE = 128 };
typedef Theorem ObservationPage[OBSERVER_PAGE_SIZE][OBSERVER_MODES];
struct FourColorObservationProofs {
  FourColorScans *defs;FourColorScanProofs *scans;size_t limit,pageCount;
  ObservationPage **pages;
  Theorem diagonal[4],zero,unit;
};
static Symbol out(Theorem t){return get_thm(t)->out;}
static Theorem sub1(Theorem d,Theorem a,Theorem b,Theorem v){Theorem t=theory_scratch_reserve(1);theory_require(rule_substitute1(d,a,b,v,t),"observer substitution1");return t;}
static Theorem sub2(Theorem d,Theorem a,Theorem b,Theorem v){Theorem t=theory_scratch_reserve(1);theory_require(rule_substitute2(d,a,b,v,t),"observer substitution2");return t;}
FourColorObservationProofs *four_color_observation_proofs_begin(FourColorScans*d,FourColorScanProofs*s){
  FourColorObservationProofs*p=calloc(1,sizeof(*p));theory_require(p!=NULL,"observer proof arena");
  p->defs=d;p->scans=s;p->limit=get_last_const()+1;
  /* Most symbols in a shared theory do not belong to this observer. */
  p->pageCount=(p->limit-1)/OBSERVER_PAGE_SIZE+1;
  p->pages=calloc(p->pageCount,sizeof(*p->pages));
  theory_require(p->pages!=NULL,"observer proof cache");
  for(unsigned c=0;c<4;++c)p->diagonal[c]=theory_retain(theory_define(four_color_scan_cons(d,c),X,X));
  ScratchMark mark=theory_scratch_mark();
  p->zero=theory_retain(proof_as_application(proof_trans(proof_symm(bool_and_false(Y)),
      proof_equation(proof_instantiate(boolean.commutative,Y,boolean.False))),boolean.And,boolean.False,Y));
  p->unit=theory_retain(proof_as_application(proof_trans(proof_equation(proof_instantiate(boolean.identity,Y,Y)),
      proof_equation(proof_instantiate(boolean.commutative,Y,boolean.True))),boolean.And,boolean.True,Y));
  theory_scratch_reset(mark);return p;
}
Theorem four_color_observation_law(FourColorObservationProofs*p,FourColorObservation v,unsigned mode){
  theory_require(mode<OBSERVER_MODES&&v.symbol<p->limit,"observer law index");
  ObservationPage **page=&p->pages[v.symbol/OBSERVER_PAGE_SIZE];
  if(!*page){
    *page=calloc(1,sizeof(**page));
    theory_require(*page!=NULL,"observer proof cache page");
  }
  Theorem *cached=&(**page)[v.symbol%OBSERVER_PAGE_SIZE][mode];
  if(*cached)return *cached;
  ScratchMark mark=theory_scratch_mark();
  if(mode==5){
    Theorem t=four_color_scan_normalized_law(p->scans,v.predicate);
    Symbol norm=get_thm(t)->x;Theorem x=proof_app(X,norm,Y);
    t=sub2(four_color_scan_unary_law(p->scans,v.predicate),x,x,t);
    Theorem d=theory_node(v.symbol).definition;
    Theorem result=sub2(d,t,proof_app(Y,norm,Y),d);
    *cached=theory_retain(result);theory_scratch_reset(mark);return *cached;
  }
  Theorem t=mode?four_color_scan_cons_law(p->scans,v.predicate,mode-1):four_color_scan_empty_law(p->scans,v.predicate);
  Symbol arg=mode?out(p->diagonal[mode-1]):boolean.False,r=out(t);
  Theorem value;
  if(mode&&mode<4&&!v.terminal){
    Symbol n=v.next[mode-1];Theorem d=theory_define(boolean.And,v.weight,n);Symbol expected=out(d);
    if(r!=expected){
      Theorem evaluated;
      if(n==boolean.False)evaluated=proof_as_application(proof_symm(bool_and_false(v.weight)),boolean.And,v.weight,n);
      else if(v.weight==boolean.False)evaluated=proof_instantiate(p->zero,X,n);
      else if(v.weight==boolean.True)evaluated=proof_instantiate(p->unit,X,n);
      else {theory_require(false,"weighted scan transition shape");evaluated=0;}
      theory_require(out(evaluated)==r,"weighted scan Boolean reduction");
      t=proof_as_application(proof_trans(proof_equation_symm(evaluated),proof_equation(t)),v.predicate,get_thm(t)->x,get_thm(t)->y);
      r=expected;
    }
    /* Associate once in the exact accumulator-preserving output form. */
    value=proof_as_application(proof_equation_symm(proof_instantiate3(boolean.associative,v.weight,n,Y)),boolean.And,r,Y);
  }else value=r==boolean.True?p->unit:p->zero;
  /* A scan is unary, but the observer is binary. Keep its Y untouched. */
  if(mode){
    Theorem unary;
    if(!v.terminal&&mode<4){
      Theorem d=theory_define(boolean.And,v.weight,v.next[mode-1]);
      unary=sub2(d,proof_app(v.weight,X,X),four_color_scan_unary_law(p->scans,v.next[mode-1]),d);
    }else unary=proof_app(r,X,X);
    t=sub1(t,p->diagonal[mode-1],p->diagonal[mode-1],unary);
  }
  Theorem x=proof_app(X,arg,Y);
  t=sub2(four_color_scan_unary_law(p->scans,v.predicate),x,x,t);
  Theorem d=theory_node(v.symbol).definition;
  ThmBody body=*get_thm(d);theory_require(body.f==boolean.And&&body.x==v.predicate&&body.y==Y,"observer definition");
  Theorem result=sub2(d,t,proof_app(Y,arg,Y),value);
  *cached=theory_retain(result);theory_scratch_reset(mark);return *cached;
}
void four_color_observation_proofs_end(FourColorObservationProofs*p){if(p){
  for(size_t i=0;i<p->pageCount;++i){
    ObservationPage *page=p->pages[i];
    if(!page)continue;
    for(size_t j=0;j<OBSERVER_PAGE_SIZE;++j)
      for(unsigned m=0;m<OBSERVER_MODES;++m)
        if((*page)[j][m])theory_release((*page)[j][m]);
    free(page);
  }
  free(p->pages);
  for(unsigned c=0;c<4;++c)theory_release(p->diagonal[c]);
  theory_release(p->zero);theory_release(p->unit);free(p);
}}
