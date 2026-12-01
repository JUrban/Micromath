#include "flips.h"
#include "internal.h"
#include <stdlib.h>
/* X=program, Y=letter. Outside 1,2,3 use the invalid/zero row. */
static Symbol entry(DefinitionState *s) {
  Operations o=operations(s);Symbol succ=require_successor(s);
  Symbol two=E(U(succ,ONE)),three=E(U(succ,R(two)));
  return E(ITE(EQ(R(Y),ONE),P0(P0(R(X))),
    ITE(EQ(R(Y),R(two)),P1(P0(R(X))),
      ITE(EQ(R(Y),R(three)),P0(P1(R(X))),P1(P1(R(X)))))));
}
GET(require_color_program_entry,"colorProgramEntry",2,entry)
static Symbol emit(DefinitionState *s) {
  Operations o=operations(s);Symbol e=require_color_program_entry(s);
  /* Zero is the copy-input instruction, so arbitrary invalid letters are
   * preserved too. This makes the identity program genuinely normalize X,
   * rather than silently clamping non-color list elements to zero. */
  return E(ITE(EQ(P0(R(e)),ZERO),R(Y),P0(R(e))));
}
GET(require_color_program_emit,"colorProgramEmit",2,emit)
static Symbol advance(DefinitionState *s) {
  Operations o=operations(s);Symbol e=require_color_program_entry(s);
  return E(ITE(P0(P1(R(e))),R(X),P1(P1(R(e)))));
}
GET(require_color_program_advance,"colorProgramAdvance",2,advance)
/* X=(word,initial program), Y=number of letters consumed. The state after n
 * letters is obtained by ordinary natural recursion; no trace closure or
 * finite color-word assumption is made. */
static Symbol state(DefinitionState *s) {
  Operations o=operations(s);Symbol rec=require_natural_recursion(s),
    nat=require_to_nat(s),at=require_graph_apply(s),norm=require_to_list(s),
    next=require_color_program_advance(s);
  return E(A(rec,PAIR(P1(R(X)),U(nat,R(Y))),
    A(next,P1(B),A(at,L(U(norm,P0(R(X)))),P0(B)))));
}
GET(require_color_program_state,"colorProgramState",2,state)
static Symbol run(DefinitionState *s) {
  Operations o=operations(s);Symbol st=require_color_program_state(s),
    len=require_list_length(s),norm=require_to_list(s),at=require_graph_apply(s),
    graph=require_function_graph(s),em=require_color_program_emit(s);
  return E(A(graph,U(len,R(X)),A(em,
    A(st,L(PAIR(R(X),R(Y))),B),A(at,L(U(norm,R(X))),B))));
}
GET(require_color_program_run,"colorProgramRun",2,run)
Symbol four_color_identity_program(DefinitionState*s) {
  Operations o=operations(s);Symbol succ=require_successor(s),colors[4],rows[4];
  colors[0]=o.one;colors[1]=definition_unary(s,succ,o.one);
  colors[2]=definition_unary(s,succ,colors[1]);colors[3]=o.zero;
  for(unsigned i=0;i<4;++i)rows[i]=E(PAIR(R(colors[i]),PAIR(ONE,ZERO)));
  return E(PAIR(PAIR(R(rows[0]),R(rows[1])),PAIR(R(rows[2]),R(rows[3]))));
}
struct FourColorFlips {
  DefinitionState *s;FourColorScans *scans;
  FourColorFlip *states;size_t size,cap;
  unsigned *index; /* direction * six zero-fixing palettes * 16384 masks */
  unsigned palette[6];Symbol run;
};
FourColorFlips *four_color_flips_begin(DefinitionState *s,FourColorScans *scans) {
  FourColorFlips *p=calloc(1,sizeof(*p));definitions_require(p!=NULL,"flip definitions");
  p->s=s;p->scans=scans;p->cap=64;
  p->states=calloc(p->cap,sizeof(*p->states));p->index=calloc(3*6*16384,sizeof(*p->index));
  definitions_require(p->states&&p->index,"flip index");
  unsigned n=0;for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)
    for(unsigned c=1;c<4;++c)if(c!=a&&c!=b)p->palette[n++]=(a<<2)|(b<<4)|(c<<6);
  p->run=require_color_program_run(s);return p;
}
unsigned four_color_flip(FourColorFlips *p,unsigned d,unsigned pal,unsigned mask) {
  definitions_require(d>=1&&d<=3&&mask<16384,"flip parameters");
  unsigned pi=0;while(pi<6&&p->palette[pi]!=pal)++pi;
  definitions_require(pi<6,"edge palette fixes zero");if(!mask)d=1;
  unsigned key=((d-1)*6+pi)*16384+mask;
  if(p->index[key])return p->index[key]-1;
  if(p->size==p->cap){p->cap*=2;p->states=realloc(p->states,p->cap*sizeof(*p->states));definitions_require(p->states!=NULL,"flip capacity");}
  unsigned id=p->size++;p->index[key]=id+1;
  FourColorFlip v={.direction=d,.palette=pal,.mask=mask};
  DefinitionState *s=p->s;Operations o=operations(s);Symbol row[4];
  for(unsigned c=0;c<4;++c){
    bool active=c<3&&c+1!=d;
    bool self=!active||!mask;
    v.next[c]=self?id:four_color_flip(p,d,pal,mask>>1);
    unsigned e=c==3?0:(c+1)^((active&&(mask&1))?d:0);
    v.color[c]=c==3?3:((pal>>(2*e))&3)-1;
    Symbol output=four_color_scan_color(p->scans,v.color[c]);
    Symbol child=self?o.zero:p->states[v.next[c]].program;
    row[c]=E(PAIR(R(output),PAIR(self?ONE:ZERO,R(child))));
  }
  v.program=E(PAIR(PAIR(R(row[0]),R(row[1])),PAIR(R(row[2]),R(row[3]))));
  v.symbol=!mask&&pal==228?X:definition_term(s,p->run,X,v.program);
  p->states[id]=v;return id;
}
FourColorFlip four_color_flip_view(const FourColorFlips*p,unsigned i){definitions_require(i<p->size,"flip index");return p->states[i];}
size_t four_color_flip_size(const FourColorFlips*p){return p->size;}
Symbol four_color_flip_identity_program(FourColorFlips*p){unsigned i=four_color_flip(p,1,228,0);return p->states[i].program;}
void four_color_flip_interfaces(FourColorFlips *p,Symbol lhs[3],Symbol rhs[3]) {
  DefinitionState*s=p->s;Operations o=operations(s);
  Symbol run=p->run,cons=require_list_cons(s),em=require_color_program_emit(s),
    adv=require_color_program_advance(s),norm=require_to_list(s);
  lhs[0]=E(A(run,ZERO,R(Y)));rhs[0]=o.zero;
  lhs[1]=E(A(run,A(cons,P0(R(X)),P1(R(X))),R(Y)));
  rhs[1]=E(A(cons,A(em,R(Y),P0(R(X))),A(run,P1(R(X)),A(adv,R(Y),P0(R(X))))));
  Symbol identity=four_color_flip_identity_program(p);
  lhs[2]=E(A(run,R(X),R(identity)));rhs[2]=E(U(norm,R(X)));
}
void four_color_flips_end(FourColorFlips*p){if(p){free(p->states);free(p->index);free(p);}}
