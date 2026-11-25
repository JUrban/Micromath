#include "internal.h"
#include "structural-laws.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/encoding.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/core/lemma-store.h"
#include <stdio.h>
/* The scan's meaning is proved once for an arbitrary prefix. Extensionality
 * then closes list equality; no concrete entries or lengths are enumerated. */
typedef struct {
 DefinitionState *s;
 Symbol scan,row,at,len,list,nat,norm,su,succ,graph,lhs,rhs;
 Theorem zero,step,prefix;
} EqualityProof;
static EqualityProof *active;
static Theorem chain(Theorem a,Theorem b) {
 a=proof_equation(a);b=proof_equation(b);
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem rewrite(Theorem fact,Theorem equality) {
 equality=proof_equation(equality);
 return logic_rewrite(fol_align_conclusion(fact,get_thm(equality)->out),equality);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem use(Theorem rule,Theorem fact) {
 ThmBody p=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,p.x));
}
static Theorem law(EqualityProof*p,const char*name,bool arithmetic,Symbol a,Symbol b) {
 const DefinitionChallenge*c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arithmetic?require_arithmetic_theorem(p->s,c):require_set_theory_theorem(p->s,c);
 Symbol f=definition_require(p->s,&c->recipe);
 return proof_equation(proof_template_instantiate(chain(proof_equation(t),opened(f,X,Y)),a,b));
}
static Symbol row_body(EqualityProof*p,Symbol data) {
 Symbol a=unary(boolean.P0,data),b=unary(boolean.P1,data),k=context.Bvar0;
 return eq_value(term(p->at,ctx_lift(a),k),term(p->at,ctx_lift(b),k));
}
static Symbol all_rows(EqualityProof*p,Symbol n,Symbol data) {
 return quant_all_implies(set_in(context.Bvar0,ctx_lift(n)),row_body(p,data));
}
static Theorem successor(EqualityProof*p,Symbol n,Theorem number) {
 Theorem normal=use(law(p,"to-nat-identity",true,n,Y),number);
 return logic_eq_transitive(under(get_thm(number)->x,opened(p->su,n,n)),
     fol_object_congruence(normal,unary(p->succ,context.Bvar0)));
}
static Theorem prefix_step(Symbol n,Theorem number,Theorem hypothesis) {
 EqualityProof*p=active;Symbol g=get_thm(number)->x,b=context.Bvar0,
  sn=unary(p->succ,n),r=term(p->row,n,Y);
 Theorem t=logic_eq_symmetry(fol_object_congruence(successor(p,n,number),term(p->scan,b,ctx_lift(Y))));
 t=logic_eq_transitive(t,under(g,proof_equation(proof_template_instantiate(p->step,n,Y))));
 Theorem normal=use(law(p,"to-nat-identity",true,n,Y),number);
 t=logic_eq_transitive(t,fol_object_congruence(normal,both(term(p->scan,b,ctx_lift(Y)),term(p->row,b,ctx_lift(Y)))));
 hypothesis=fol_align_conclusion(hypothesis,eq_value(term(p->scan,n,Y),all_rows(p,n,Y)));
 t=logic_eq_transitive(t,logic_eq_argument(boolean.And,hypothesis,r,false));
 t=logic_eq_transitive(t,under(g,proof_congruence(boolean.And,proof_refl(all_rows(p,n,Y)),opened(p->row,n,Y))));
 Symbol body=row_body(p,Y),all=all_rows(p,sn,Y);
 Theorem quant=proof_congruence(quantifiers.AllImpl,
     proof_congruence(sets.In,proof_refl(b),proof_diagonal_congruence(context.Lift,opened(p->succ,n,n))),proof_refl(body));
 quant=chain(quant,set_all_insert(n,n,body));
 Theorem evaluated=chain(ite_round_definition(ctx_let(n,body)),fol_evaluate(n,body));
 quant=chain(quant,proof_congruence(boolean.And,proof_refl(all_rows(p,n,Y)),evaluated));
 theory_require(get_thm(quant)->out==all,"equality scan universal successor source");
 return logic_eq_transitive(t,under(g,proof_symm(quant)));
}
static Theorem build_prefix(void*data) {
 EqualityProof*p=data;
 Symbol body=row_body(p,Y);
 Theorem base=proof_equation(proof_template_instantiate(p->zero,X,Y));
 Theorem empty=proof_equation(set_all_empty(body));base=chain(base,proof_symm(empty));
 Symbol b=context.Bvar0,free=ctx_lift(Y),predicate=eq_value(term(p->scan,b,free),all_rows(p,b,free));
 EqualityProof*saved=active;active=p;
 Theorem all=arithmetic_natural_induction(p->s,predicate,proof_equation(eq_introduce(base)),prefix_step,p->norm);
 active=saved;
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),X);
 return logic_close(fol_align_conclusion(at,term(boolean.Impl,unary(p->nat,X),eq_value(term(p->scan,X,Y),all_rows(p,X,Y)))));
}
static Theorem prefix_at(EqualityProof*p,Symbol n,Symbol data,Theorem number) {
 return use(proof_equation(proof_template_instantiate(p->prefix,n,data)),number);
}
static Theorem natural_index(EqualityProof*p,Symbol word,Symbol n,Theorem bound) {
 Theorem size=logic_from_truth(get_thm(bound)->x,list_truth(p->s,"list-length-natural",word,Y));
 return use(law(p,"nat-member",false,unary(p->len,word),n),bool_implications_conjoin(size,bound));
}
static Theorem reverse_values(Symbol n,Symbol g,void*data) {
 EqualityProof*p=data;
 Symbol a=unary(p->list,X),bound=set_in(n,unary(p->len,a));
 Theorem left=rewrite(logic_extract(g,bound),proof_congruence(sets.In,proof_refl(n),list_equation(p->s,"list-length-normalized",X,Y)));
 Symbol lens=eq_value(unary(p->len,X),unary(p->len,Y));
 Theorem right=fol_eq_rewrite_bounded(left,logic_eq_argument(sets.In,logic_extract(g,lens),n,true),NULL);
 Theorem number=natural_index(p,X,n,left);
 Symbol packed=term(boolean.Pair,X,Y),size=unary(p->len,X),scan=term(p->scan,size,packed);
 Theorem all=logic_eq_rewrite(logic_extract(g,scan),prefix_at(p,size,packed,
      logic_from_truth(g,list_truth(p->s,"list-length-natural",X,Y))));
 Theorem values=fol_apply_bounded(fol_all_eliminate(all,n),left,NULL);
 values=fol_align_conclusion(values,eq_value(term(p->at,X,n),term(p->at,Y,n)));
 Theorem av=four_color_bounded_value(p->s,X,n,number,left),bv=four_color_bounded_value(p->s,Y,n,number,right);
 return logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(av),values),bv);
}
static Theorem build_equality(void*data) {
 EqualityProof*p=data;Symbol a=unary(p->list,X),b=unary(p->list,Y),
  la=unary(p->len,X),lb=unary(p->len,Y),same=eq_value(a,b),lens=eq_value(la,lb),
  packed=term(boolean.Pair,X,Y),scan=term(p->scan,la,packed),rhs=both(lens,scan);
 Theorem lengths=fol_object_congruence(logic_assume(same),unary(require_function_domain(p->s),context.Bvar0));
 lengths=logic_rewrite(lengths,proof_congruence(equality_axioms.Eq,proof_symm(opened(p->len,X,X)),proof_symm(opened(p->len,Y,Y))));
 Symbol all=all_rows(p,la,packed),n=fol_witness(all,false),h=both(same,set_in(n,la));
 Theorem bound=logic_and_right(logic_assume(h)),number=natural_index(p,X,n,bound);
 Theorem other=fol_eq_rewrite_bounded(bound,logic_eq_argument(sets.In,logic_weaken(h,lengths),n,true),NULL);
 Theorem av=four_color_bounded_value(p->s,X,n,number,bound),bv=four_color_bounded_value(p->s,Y,n,number,other);
 Theorem values=fol_object_congruence(logic_extract(h,same),term(p->graph,context.Bvar0,ctx_lift(n)));
 values=logic_eq_transitive(logic_eq_transitive(av,values),logic_eq_symmetry(bv));
 Theorem allproof=fol_all_intro(all,logic_curry(values));
 Theorem scanproof=logic_eq_rewrite(allproof,logic_eq_symmetry(prefix_at(p,la,packed,
     logic_from_truth(same,list_truth(p->s,"list-length-natural",X,Y)))));
 lengths=fol_align_conclusion(lengths,lens);
 Theorem forward=bool_implications_conjoin(lengths,scanproof);
 Theorem va=logic_from_truth(rhs,list_truth(p->s,"to-list-valid",X,Y)),
         vb=logic_from_truth(rhs,list_truth(p->s,"to-list-valid",Y,Y));
 Theorem lengthView=proof_congruence(equality_axioms.Eq,
     proof_symm(list_equation(p->s,"list-length-normalized",X,Y)),proof_symm(list_equation(p->s,"list-length-normalized",Y,Y)));
 Theorem eqLengths=logic_rewrite(fol_align_conclusion(logic_extract(rhs,lens),get_thm(lengthView)->out),lengthView);
 Theorem backward=list_extensionality(p->s,a,b,va,vb,eqLengths,reverse_values,p);
 Theorem out=bool_implies_antisymm(forward,backward);
 return chain(chain(fol_equal(p->lhs,get_thm(out)->out),out),fol_equal(get_thm(out)->f,p->rhs));
}
Theorem four_color_list_equality(DefinitionState*s,Symbol lhs,Symbol rhs) {
 EqualityProof p={.s=s,.lhs=lhs,.rhs=rhs,.scan=four_color_encoding_require(s,AD_LIST_EQ_ALL),.row=four_color_encoding_require(s,AD_LIST_EQ_ROW),
  .at=four_color_structure_require(s,SC_AT),.len=require_list_length(s),.list=require_to_list(s),
  .nat=require_natural(s),.norm=require_to_nat(s),.su=require_natural_successor(s),.succ=require_successor(s),.graph=require_graph_apply(s)};
 char name[32];snprintf(name,sizeof name,"%u-zero",SC_OPS+AD_LIST_EQ_ALL);
 p.zero=four_color_structural_law(s,name,term(p.scan,boolean.False,Y),boolean.True);
 snprintf(name,sizeof name,"%u-step",SC_OPS+AD_LIST_EQ_ALL);
 Symbol nx=unary(p.norm,X);
 p.step=four_color_structural_law(s,name,term(p.scan,unary(p.su,X),Y),both(term(p.scan,nx,Y),term(p.row,nx,Y)));
 const char*deps[]={"list-length-natural","list-length-normalized","to-list-valid","to-list-identity"};
 for(size_t i=0;i<sizeof deps/sizeof*deps;++i)(void)list_truth(s,deps[i],X,Y);
 (void)law(&p,"nat-weak-induction",false,X,Y);(void)law(&p,"nat-member",false,X,Y);(void)law(&p,"to-nat-identity",true,X,Y);
 (void)fun_extensionality(X,Y);(void)set_all_empty(Y);(void)set_all_insert(X,X,Y);
 FolOperator ops[]={{p.scan,0,2},{p.row,0,2},{p.at,0,2},{p.len,0,1},{p.list,0,1},{p.nat,0,1},{p.norm,0,1},{p.su,0,1},{p.succ,0,1},{p.graph,0,2},{require_function_domain(s),0,1}};
 FolFold folds[sizeof ops/sizeof*ops];fol_operators_begin(folds,sizeof ops/sizeof*ops,ops);
 Symbol formula=term(boolean.Impl,unary(p.nat,X),eq_value(term(p.scan,X,Y),all_rows(&p,X,Y)));
 p.prefix=lemma_require("lemma.fourcolor.encoding.equality-prefix.v1",(ThmBody){boolean.True,formula,X,Y},build_prefix,&p);
 Theorem out=lemma_require("lemma.fourcolor.encoding.list-equality.v1",(ThmBody){lhs,rhs,X,Y},build_equality,&p);
 fol_operators_end(folds,sizeof ops/sizeof*ops);return out;
}
