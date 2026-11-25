#include "compatibility.h"
#include "internal.h"
#include <stdlib.h>
#include <limits.h>
typedef struct {unsigned mask,tail,state[4];} Suffix;
struct FourColorCompatibilities {
  DefinitionState*s;FourColorScans*scans;
  Suffix *suffix;size_t suffixes,suffix_capacity;
  unsigned *index;size_t index_capacity;
  FourColorCompatibility *states;size_t size,capacity;
};
static size_t slot(const FourColorCompatibilities*p,unsigned mask,unsigned tail){
  size_t i=((uint64_t)tail*UINT64_C(11400714819323198485)+mask)&(p->index_capacity-1);
  while(p->index[i]){Suffix v=p->suffix[p->index[i]];if(v.mask==mask&&v.tail==tail)break;i=(i+1)&(p->index_capacity-1);}return i;
}
static unsigned suffix(FourColorCompatibilities*p,unsigned mask,unsigned tail){
  if(p->suffixes*2>=p->index_capacity){
    free(p->index);p->index_capacity*=2;p->index=calloc(p->index_capacity,sizeof(*p->index));
    definitions_require(p->index!=NULL,"compatibility suffix index");
    for(unsigned i=1;i<p->suffixes;++i)p->index[slot(p,p->suffix[i].mask,p->suffix[i].tail)]=i;
  }
  size_t at=slot(p,mask,tail);if(p->index[at])return p->index[at];
  if(p->suffixes==p->suffix_capacity){p->suffix_capacity*=2;
    p->suffix=realloc(p->suffix,p->suffix_capacity*sizeof(*p->suffix));definitions_require(p->suffix!=NULL,"compatibility suffix arena");}
  definitions_require(p->suffixes<UINT_MAX,"compatibility suffix count");
  unsigned i=p->suffixes++;p->suffix[i]=(Suffix){.mask=mask,.tail=tail};p->index[at]=i;return i;
}
static unsigned state(FourColorCompatibilities*p,unsigned sid,unsigned color){
  if(p->suffix[sid].state[color])return p->suffix[sid].state[color];
  if(p->size==p->capacity){p->capacity*=2;p->states=realloc(p->states,p->capacity*sizeof(*p->states));definitions_require(p->states!=NULL,"compatibility states");}
  definitions_require(p->size<UINT_MAX,"compatibility state count");
  unsigned id=p->size++;p->suffix[sid].state[color]=id;
  FourColorCompatibility v={.suffix=sid,.color=color};
  DefinitionState*s=p->s;Operations o=operations(s);Suffix param=p->suffix[sid];
  if(!sid)v.symbol=color?o.zero:four_color_scan_empty(p->scans);
  else if(!(param.mask&(1u<<color)))v.symbol=o.zero;
  else {
    Symbol terms[3];
    for(unsigned c=0;c<3;++c){
      v.next[c]=state(p,param.tail,color^(c+1));
      terms[c]=four_color_scan_case(p->scans,c,p->states[v.next[c]].symbol);
    }
    v.symbol=four_color_scan_cases(p->scans,terms);
  }
  p->states[id]=v;return id;
}
FourColorCompatibilities *four_color_compatibilities_begin(DefinitionState*s,FourColorScans*scans){
  FourColorCompatibilities*p=calloc(1,sizeof(*p));definitions_require(p!=NULL,"compatibility arena");
  p->s=s;p->scans=scans;p->suffix_capacity=p->capacity=64;p->index_capacity=128;
  p->suffix=calloc(p->suffix_capacity,sizeof(*p->suffix));p->states=calloc(p->capacity,sizeof(*p->states));
  p->index=calloc(p->index_capacity,sizeof(*p->index));definitions_require(p->suffix&&p->states&&p->index,"compatibility storage");
  p->suffixes=p->size=1;p->states[0].symbol=definition_symbol(s,"bool.False");return p;
}
unsigned four_color_compatibility(FourColorCompatibilities*p,const unsigned*masks,size_t n,unsigned color){
  definitions_require(n<=64&&color<4&&(!n||masks),"compatibility parameters");
  unsigned sid=0;for(size_t i=n;i--;){definitions_require(masks[i]<16,"allowed color mask");sid=suffix(p,masks[i],sid);}
  return state(p,sid,color);
}
FourColorCompatibility four_color_compatibility_view(const FourColorCompatibilities*p,unsigned i){definitions_require(i<p->size,"compatibility index");return p->states[i];}
size_t four_color_compatibility_size(const FourColorCompatibilities*p){return p->size;}
size_t four_color_compatibility_suffixes(const FourColorCompatibilities*p){return p->suffixes;}
size_t four_color_compatibility_masks(const FourColorCompatibilities*p,unsigned i,unsigned*out,size_t cap){
  FourColorCompatibility v=four_color_compatibility_view(p,i);size_t n=0;
  for(unsigned sid=v.suffix;sid;sid=p->suffix[sid].tail){definitions_require(n<cap&&out,"compatibility suffix output");out[n++]=p->suffix[sid].mask;}return n;
}
void four_color_compatibilities_end(FourColorCompatibilities*p){if(p){free(p->suffix);free(p->index);free(p->states);free(p);}}
