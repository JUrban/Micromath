#include "scans.h"
#include "internal.h"
#include <stdlib.h>
struct FourColorScans {
  DefinitionState *s;
  unsigned width;
  size_t size,capacity;
  unsigned *index;
  FourColorCount *counts;
  Symbol zero,one,empty,head,tail,sel[4],cons[4],color[4];
};
FourColorScans *four_color_scans_begin(DefinitionState *s,unsigned width) {
  definitions_require(width<=64,"bounded finite scan width");
  FourColorScans *p=calloc(1,sizeof(*p));definitions_require(p!=NULL,"scan arena");
  p->s=s;p->width=width;p->capacity=1+12*(width+1)*(width+1);
  p->counts=calloc(p->capacity,sizeof(*p->counts));p->index=calloc(p->capacity,sizeof(*p->index));
  definitions_require(p->counts&&p->index,"scan states");
  Operations o=operations(s);p->zero=o.zero;p->one=o.one;
  Symbol succ=require_successor(s),norm=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),cons=require_list_cons(s);
  p->tail=require_list_tail(s);
  p->color[0]=o.one;p->color[1]=definition_unary(s,succ,o.one);
  p->color[2]=definition_unary(s,succ,p->color[1]);p->color[3]=o.zero;
  p->empty=E(EQ(U(len,R(X)),ZERO));
  p->head=E(A(at,U(norm,R(X)),ZERO));
  for(unsigned c=0;c<4;++c) {
    p->cons[c]=definition_term(s,cons,p->color[c],X);
    p->sel[c]=E(AND(NOT(R(p->empty)),EQ(R(p->head),R(p->color[c]))));
  }
  p->size=1;p->counts[0].symbol=o.zero;return p;
}
Symbol four_color_scan_case(FourColorScans*p,unsigned c,Symbol child){
  definitions_require(c<3,"valid scan letter");DefinitionState*s=p->s;Operations o=operations(s);
  return child==p->zero?p->zero:E(AND(R(p->sel[c]),U(child,R(p->tail))));
}
Symbol four_color_scan_cases(FourColorScans*p,const Symbol terms[3]){
  DefinitionState*s=p->s;Operations o=operations(s);Symbol rest=terms[2];
  for(unsigned c=2;c--;){if(rest==p->zero)rest=terms[c];else if(terms[c]!=p->zero)rest=E(OR(R(terms[c]),R(rest)));}
  return rest;
}
static unsigned count_key(FourColorScans *p,unsigned d,unsigned n,unsigned r,unsigned x) {
  return 1+(((d-1)*(p->width+1)+n)*(p->width+1)+r)*4+x;
}
unsigned four_color_count(FourColorScans *p,unsigned d,int n,int r,unsigned x) {
  definitions_require(d<=3&&x<4&&n<=(int)p->width,"scan parameters");
  if(!d||n<0||r<0||r>n)return 0;
  unsigned key=count_key(p,d,n,r,x);
  if(p->index[key])return p->index[key];
  unsigned id=p->size++;definitions_require(p->size<=p->capacity,"scan capacity");p->index[key]=id;
  FourColorCount v={.direction=d,.length=(unsigned)n,.remaining=(unsigned)r,.xor_value=x};
  if(!n)v.symbol=(r==0&&x==0)?p->empty:p->zero;
  else {
    Symbol terms[3];
    for(unsigned c=0;c<3;++c) {
      v.next[c]=four_color_count(p,d,n-1,r-((c+1)!=d),x^(c+1));
      Symbol child=p->counts[v.next[c]].symbol;
      terms[c]=four_color_scan_case(p,c,child);
    }
    v.symbol=four_color_scan_cases(p,terms);
  }
  p->counts[id]=v;return id;
}
size_t four_color_count_size(const FourColorScans *p){return p->size;}
FourColorCount four_color_count_view(const FourColorScans *p,unsigned i){definitions_require(i<p->size,"count index");return p->counts[i];}
Symbol four_color_scan_cons(const FourColorScans *p,unsigned c){definitions_require(c<4,"packed color");return p->cons[c];}
Symbol four_color_scan_color(const FourColorScans *p,unsigned c){definitions_require(c<4,"packed color");return p->color[c];}
Symbol four_color_scan_selector(const FourColorScans *p,unsigned c){definitions_require(c<4,"packed color");return p->sel[c];}
Symbol four_color_scan_empty(const FourColorScans *p){return p->empty;}
Symbol four_color_scan_head(const FourColorScans *p){return p->head;}
void four_color_scans_end(FourColorScans *p){if(p){free(p->counts);free(p->index);free(p);}}
