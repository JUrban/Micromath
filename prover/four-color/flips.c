#include "flips.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/lists/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/sets/algebra.h"
#include "definitions/functions.h"
#include <stdlib.h>
#include <string.h>
struct FourColorFlipProofs {
  DefinitionState*s;FourColorFlips*defs;FourColorScans*scans;
  Symbol run,entry,emit,advance,cons,norm,color[4],construct[4];
  Theorem interface[3],row[4],recurrence[4],normalize[4],zero[4],empty_rule;
  Theorem *base,*laws,patterns[4][4][3];size_t size,capacity;
};
static void grow_states(FourColorFlipProofs*p){
  size_t n=four_color_flip_size(p->defs);
  if(n<=p->size)return;
  if(n>p->capacity){
    size_t c=p->capacity?p->capacity:64;while(c<n)c*=2;
    theory_require(c<=SIZE_MAX/4/sizeof(Theorem),"flip cache capacity");
    p->base=realloc(p->base,c*sizeof(Theorem));p->laws=realloc(p->laws,4*c*sizeof(Theorem));
    theory_require(p->base&&p->laws,"flip law cache");
    memset(p->base+p->capacity,0,(c-p->capacity)*sizeof(Theorem));
    memset(p->laws+4*p->capacity,0,4*(c-p->capacity)*sizeof(Theorem));p->capacity=c;
  }
  p->size=n;
}
static Symbol out(Theorem t){return get_thm(t)->out;}
static Theorem chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=out(b))a=proof_trans(a,fol_equal(get_thm(a)->f,out(b)));
  return proof_trans(a,b);
}
static Theorem sub2(Theorem d,Theorem a,Theorem b,Theorem v){
  Theorem t=theory_scratch_reserve(1);theory_require(rule_substitute2(d,a,b,v,t),"flip specialization");return t;
}
static Theorem opened(Symbol op,Symbol a,Symbol b){
  Theorem dt=theory_node(op).definition;ThmBody d=*get_thm(dt);
  Theorem x=proof_template_substitute(d.x,a,b),y=d.x==d.y?x:proof_template_substitute(d.y,a,b);
  return proof_equation_symm(sub2(dt,x,y,proof_app(d.f,out(x),out(y))));
}
static Theorem constant(Symbol s){
  TheoryNode n=theory_node(s);if(n.constant)return n.constant;
  theory_require(n.definition!=0,"closed flip table");ThmBody d=*get_thm(n.definition);
  Theorem a=constant(d.x),b=d.x==d.y?a:constant(d.y),t=theory_reserve(2);
  theory_require(rule_substitute2(n.definition,a,b,n.definition,t)&&
    rule_substitute2(n.definition,a+1,b+1,n.definition,t+1),"constant flip table");
  theory_constant(s,t);return t;
}
void four_color_flip_prepare_programs(FourColorFlips *defs) {
  for(size_t i=0;i<four_color_flip_size(defs);++i)constant(four_color_flip_view(defs,i).program);
}
static Symbol row(Symbol program,unsigned c){
  Symbol h=unary(c<2?boolean.P0:boolean.P1,program);
  return unary(c%2?boolean.P1:boolean.P0,h);
}
static Theorem project(Symbol op,Theorem e){
  Theorem t=proof_diagonal_congruence(op,e);Symbol v=get_thm(e)->f;
  return chain(t,proof_equation(proof_app(op,v,v)));
}
/* The empty run is immediate from its graph definition. Keep this ordinary
 * theorem separate from the two induction interfaces still supplied by the
 * isolated experiment. */
static Theorem empty_run(void *data) {
  FourColorFlipProofs*p=data;Symbol graph=require_function_graph(p->s);
  Theorem t=opened(p->run,boolean.False,Y);
  ThmBody g=*get_thm(theory_node(get_thm(t)->f).definition);
  theory_require(g.f==graph,"run is an indexed function graph");
  t=chain(t,proof_congruence(graph,list_equation(p->s,"list-length-empty",X,Y),proof_refl(g.y)));
  Theorem e=opened(graph,boolean.False,g.y);
  ThmBody image=*get_thm(theory_node(get_thm(e)->f).definition);
  theory_require(image.f==sets.Image,"function graph is an image");
  return chain(chain(t,e),set_image_empty(image.y));
}
/* Prove a transition once with a symbolic table whose selected row has
 * the desired output and self flag. Specialization reconstructs the original
 * interned table node; it needs no semantic table equality. */
static Theorem pattern(FourColorFlipProofs*p,unsigned c,unsigned output,unsigned mode) {
  Theorem *saved=&p->patterns[c][output][mode];if(*saved)return *saved;
  ScratchMark mark=theory_scratch_mark();
  Symbol rows[4];for(unsigned j=0;j<4;++j)rows[j]=row(Y,j);
  bool self=mode==1;
  Symbol child=mode==2?four_color_flip_identity_program(p->defs):unary(boolean.P1,unary(boolean.P1,rows[c]));
  Symbol rest=term(boolean.Pair,self?boolean.True:boolean.False,child);
  rows[c]=term(boolean.Pair,p->color[output],rest);
  Symbol left=term(boolean.Pair,rows[0],rows[1]),right=term(boolean.Pair,rows[2],rows[3]);
  Symbol program=term(boolean.Pair,left,right);
  Theorem r=proof_equation(proof_template_instantiate(p->row[c],X,program));
  Theorem value=project(boolean.P0,r);
  Theorem test=chain(proof_congruence(equality_axioms.Eq,value,proof_refl(boolean.False)),p->zero[output]);
  Theorem e=ite_rewrite(test,proof_refl(p->color[c]),value);
  e=chain(e,output==3?ite_true(p->color[c],boolean.False):ite_false(p->color[c],p->color[output]));
  e=chain(opened(p->emit,program,p->color[c]),e);
  Theorem tail=project(boolean.P1,r),flag=project(boolean.P0,tail),next=project(boolean.P1,tail);
  Theorem a=ite_rewrite(flag,proof_refl(program),next);
  a=chain(a,self?ite_true(program,child):ite_false(program,child));
  a=chain(opened(p->advance,program,p->color[c]),a);
  Theorem t=proof_equation(proof_template_instantiate(p->recurrence[c],X,program));
  t=chain(t,proof_congruence(p->cons,e,proof_congruence(p->run,proof_refl(X),a)));
  Symbol tailvalue=term(p->run,X,self?program:child);
  if(mode==2){
    t=chain(t,proof_congruence(p->cons,proof_refl(p->color[output]),p->interface[2]));
    t=chain(t,p->normalize[output]);tailvalue=X;
  }
  Symbol expected=unary(p->construct[output],tailvalue);
  t=chain(t,fol_equal(get_thm(t)->f,expected));
  t=proof_as_application(proof_symm(t),p->run,p->construct[c],program);
  *saved=theory_retain(t);theory_scratch_reset(mark);return *saved;
}
FourColorFlipProofs *four_color_flip_proofs_begin(DefinitionState*s,FourColorFlips*defs,
    FourColorScans*scans,FourColorScanProofs*colors,const Theorem interfaces[3]) {
  FourColorFlipProofs*p=calloc(1,sizeof(*p));theory_require(p!=NULL,"flip compiler");
  p->s=s;p->defs=defs;p->scans=scans;p->run=require_color_program_run(s);
  p->entry=require_color_program_entry(s);p->emit=require_color_program_emit(s);
  p->advance=require_color_program_advance(s);p->cons=require_list_cons(s);p->norm=require_to_list(s);
  Symbol lhs[3],rhs[3];four_color_flip_interfaces(defs,lhs,rhs);
  theory_require(!interfaces[0],"empty run must be proved, not supplied");
  for(unsigned i=1;i<3;++i){ThmBody t=*get_thm(interfaces[i]);
    theory_require(t.out==lhs[i]&&t.f==rhs[i]&&t.x==X&&t.y==Y,"exact transducer interface");p->interface[i]=interfaces[i];}
  grow_states(p);
  Symbol ops[]={p->run,p->entry,p->emit,p->advance,p->cons,p->norm};
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)proof_recipes_add_constructor(ops[i]);
  require_list_theorem(s,list_challenge("list-cons-normalized"));
  p->interface[0]=lemma_require("four-color.color-program-empty.v1",(ThmBody){lhs[0],rhs[0],X,Y},empty_run,p);
  ScratchMark mark=theory_scratch_mark();
  for(unsigned c=0;c<4;++c){p->color[c]=four_color_scan_color(scans,c);p->construct[c]=four_color_scan_cons(scans,c);constant(p->color[c]);}
  four_color_flip_prepare_programs(defs);
  for(unsigned c=0;c<4;++c){
    Theorem t=proof_refl(row(Y,3));
    for(unsigned i=3;i--;){
      Symbol a=row(Y,i),b=get_thm(t)->f;
      t=ite_rewrite(proof_symm(four_color_scan_color_equal(colors,c,i)),proof_refl(a),t);
      t=chain(t,c==i?ite_true(a,b):ite_false(a,b));
    }
    t=chain(opened(p->entry,Y,p->color[c]),t);p->row[c]=theory_retain(t);
    Symbol pair=term(boolean.Pair,p->color[c],X);
    t=proof_equation(proof_template_instantiate(p->interface[1],pair,Y));
    p->recurrence[c]=theory_retain(t);
    p->zero[c]=theory_retain(proof_symm(four_color_scan_color_equal(colors,c,3)));
    p->normalize[c]=theory_retain(list_equation(s,"list-cons-normalized",p->color[c],X));
  }
  p->empty_rule=theory_retain(proof_as_application(proof_symm(p->interface[0]),p->run,boolean.False,Y));
  for(unsigned c=0;c<4;++c)for(unsigned output=0;output<4;++output)
    if((c==3)==(output==3))for(unsigned self=0;self<3;++self)
      (void)pattern(p,c,output,self);
  theory_scratch_reset(mark);return p;
}
Theorem four_color_flip_empty(FourColorFlipProofs*p,unsigned i){
  grow_states(p);
  theory_require(i<p->size,"flip state");if(p->base[i])return p->base[i];
  ScratchMark mark=theory_scratch_mark();FourColorFlip v=four_color_flip_view(p->defs,i);Theorem t;
  if(v.symbol==X)t=proof_app(X,boolean.False,boolean.False);
  else {
    t=proof_application_instantiate_facts(p->empty_rule,X,v.program,0,NULL);
    t=sub2(theory_node(v.symbol).definition,proof_app(X,boolean.False,boolean.False),
        proof_app(v.program,boolean.False,boolean.False),t);
  }
  theory_require(out(t)==boolean.False,"flip empty output");p->base[i]=theory_retain(t);
  theory_scratch_reset(mark);return p->base[i];
}
Theorem four_color_flip_cons(FourColorFlipProofs*p,unsigned i,unsigned c){
  grow_states(p);
  theory_require(i<p->size&&c<4,"flip transition");if(p->laws[4*i+c])return p->laws[4*i+c];
  ScratchMark mark=theory_scratch_mark();FourColorFlip v=four_color_flip_view(p->defs,i);
  Theorem templates[4],results[4];
  if(v.symbol!=X){
    for(unsigned j=0;j<4;++j){FourColorFlip next=four_color_flip_view(p->defs,v.next[j]);
      templates[j]=pattern(p,j,v.color[j],next.symbol==X?2:(v.next[j]==i?1:0));}
    proof_applications_instantiate_facts(4,templates,X,v.program,0,NULL,results);
  }
  for(unsigned j=0;j<4;++j){
    Symbol input=p->construct[j];FourColorFlip next=four_color_flip_view(p->defs,v.next[j]);
    Symbol expected=v.symbol==X?input:unary(p->construct[v.color[j]],next.symbol);Theorem t;
    if(v.symbol==X)t=proof_app(X,input,input);
    else t=sub2(theory_node(v.symbol).definition,proof_app(X,input,input),proof_app(v.program,input,input),results[j]);
    theory_require(out(t)==expected,"flip transition output");p->laws[4*i+j]=theory_retain(t);
  }
  theory_scratch_reset(mark);return p->laws[4*i+c];
}
void four_color_flip_proofs_end(FourColorFlipProofs*p){if(!p)return;
  for(unsigned c=0;c<4;++c){theory_release(p->row[c]);theory_release(p->recurrence[c]);theory_release(p->normalize[c]);theory_release(p->zero[c]);}
  for(unsigned c=0;c<4;++c)for(unsigned o=0;o<4;++o)for(unsigned b=0;b<3;++b)if(p->patterns[c][o][b])theory_release(p->patterns[c][o][b]);
  for(size_t i=0;i<p->size;++i){if(p->base[i])theory_release(p->base[i]);for(unsigned c=0;c<4;++c)if(p->laws[4*i+c])theory_release(p->laws[4*i+c]);}
  theory_release(p->empty_rule);
  free(p->base);free(p->laws);free(p);
}
