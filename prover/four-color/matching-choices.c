/* Semantic first-chord choices. The compiler composes the resulting equations;
 * these proofs have no partner-loop state or execution invariant. */
#include "internal.h"
#include "matching-folds.h"
#include "definitions/four-color/matching-code.h"
#include "definitions/four-color/masks.h"
#include "definitions/lists.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/sets/algebra.h"
#include "prover/logic/boolean-prover.h"

typedef struct {
 DefinitionState*s;
 Symbol norm,len,cons,at,graph,nat,succ,next,add,integerNext,reverse;
} Choices;
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem exact(Theorem t){
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem premise){
 law=proof_equation(law);ThmBody p=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(premise)->x,law),fol_align_conclusion(premise,p.x));
}
static Theorem named(Choices*c,unsigned family,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*d=family==0?four_color_finitary_challenge(name):family==1?arithmetic_challenge(name):set_theory_challenge(name);
 theory_require(d!=NULL,"matching choices prerequisite");
 Theorem t=family==0?require_four_color_finitary_theorem(c->s,d):family==1?require_arithmetic_theorem(c->s,d):require_set_theory_theorem(c->s,d);
 t=chain(proof_equation(t),opened(definition_require(c->s,&d->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Choices setup(DefinitionState*s){
 Choices c={.s=s,.norm=require_to_list(s),.len=require_list_length(s),.cons=require_list_cons(s),
  .at=require_graph_apply(s),.graph=require_function_graph(s),.nat=require_natural(s),.succ=require_successor(s),
  .next=require_natural_successor(s),.add=require_integer_add(s),.integerNext=require_integer_successor(s),
  .reverse=require_color_reverse_index(s)};return c;
}
static Theorem arg(Symbol op,Theorem eq,Symbol fixed,bool second){
 return fol_object_congruence(eq,term(op,second?ctx_lift(fixed):context.Bvar0,second?context.Bvar0:ctx_lift(fixed)));
}
static Theorem map(Symbol op,Theorem eq){return fol_object_congruence(eq,unary(op,context.Bvar0));}
static Theorem number(Choices*c,Symbol n,Theorem fact){return use(named(c,2,"nat-successor",n,Y),fact);}
static Theorem successor(Choices*c,Symbol n,Theorem fact){
 Theorem normal=use(named(c,1,"to-nat-identity",n,Y),fact);
 return qchain(under(get_thm(fact)->x,opened(c->next,n,n)),map(c->succ,normal));
}
static Theorem size_cons(Choices*c,Symbol a,Symbol l){
 Symbol n=unary(c->len,l);
 Theorem nn=logic_from_truth(boolean.True,list_truth(c->s,"list-length-natural",l,Y));
 return chain(list_equation(c->s,"list-cons-length",a,l),exact(logic_close(successor(c,n,nn))));
}
static Theorem normal_cons(Choices*c,Symbol a,Symbol l){
 Symbol w=term(c->cons,a,l);
 return exact(logic_close(use(list_truth(c->s,"to-list-identity",w,Y),
  logic_from_truth(boolean.True,list_truth(c->s,"list-cons-valid",a,l)))));
}
static Symbol suffix_body(Choices*c,Symbol l,Symbol k){
 return term(c->at,ctx_lift(unary(c->norm,l)),term(c->add,ctx_lift(unary(c->next,k)),context.Bvar0));
}
static Symbol suffix_count(Choices*c,Symbol l,Symbol k){return term(c->reverse,unary(c->len,unary(c->norm,l)),k);}

/* X=(head,tail), Y=k in length(tail). Discarding the chosen position after
 * cons is exactly the old suffix, with the offset increased by one. */
Theorem four_color_matching_suffix_cons(DefinitionState*s){
 Choices c=setup(s);Symbol a=boolean.P0,l=boolean.P1,k=Y,n=unary(c.len,l),sk=unary(c.succ,k),
  word=term(c.cons,a,l),g=set_in(k,n),d=term(c.reverse,n,k);
 const char*ls[]={"list-length-natural","list-length-normalized","list-cons-length","list-cons-valid","to-list-identity","list-cons-tail-value"};
 for(unsigned i=0;i<6;++i)(void)list_truth(s,ls[i],X,Y);
 const char*cs[]={"color-reverse-index-partition","color-reverse-index-translate","color-reverse-index-bound"};
 for(unsigned i=0;i<3;++i)(void)named(&c,0,cs[i],X,Y);
 const char*as[]={"to-nat-identity","natural-add-membership","natural-add-interval","int-succ-natural","int-add-succ-left"};
 for(unsigned i=0;i<5;++i)(void)named(&c,1,as[i],X,Y);
 (void)named(&c,2,"nat-successor",X,Y);(void)named(&c,2,"nat-member",X,Y);
 (void)fun_graph_congruence(s,X,X,Y);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},
  {c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.add,0,2},{c.integerNext,0,1},{c.reverse,0,2},{require_to_nat(s),0,1}};
 FolFold scopes[12];fol_operators_begin(scopes,12,ops);
 Theorem nn=logic_from_truth(g,list_truth(s,"list-length-natural",l,Y)),member=logic_assume(g),
  nk=use(named(&c,2,"nat-member",n,k),bool_implications_conjoin(nn,member)),nsk=number(&c,k,nk);
 Theorem partition=use(named(&c,0,"color-reverse-index-partition",n,k),bool_implications_conjoin(nn,member));
 Theorem nd=logic_and_left(use(named(&c,0,"color-reverse-index-bound",n,k),bool_implications_conjoin(nn,member)));
 Theorem count=under(g,chain(list_equation(s,"list-length-normalized",word,Y),size_cons(&c,a,l)));
 count=arg(c.reverse,count,sk,false);
 count=qchain(count,use(named(&c,0,"color-reverse-index-translate",n,k),bool_implications_conjoin(nn,nk)));
 count=qchain(count,under(g,proof_symm(proof_congruence(c.reverse,list_equation(s,"list-length-normalized",l,Y),proof_refl(k)))));
 Symbol left=suffix_body(&c,word,sk),right=suffix_body(&c,l,k),domain=suffix_count(&c,l,k),
  all=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(domain)),eq_value(left,right)),
  i=fol_witness(all,false),h=both(g,set_in(i,domain));
 Theorem inside=logic_and_right(logic_assume(h));
 Theorem normalizedCount=proof_congruence(c.reverse,list_equation(s,"list-length-normalized",l,Y),proof_refl(k));
 inside=fol_eq_rewrite_bounded(inside,logic_eq_argument(sets.In,under(h,normalizedCount),i,true),NULL);
 Theorem ni=use(named(&c,2,"nat-member",d,i),bool_implications_conjoin(logic_weaken(h,nd),inside));
 Theorem order=use(named(&c,1,"natural-add-membership",term(boolean.Pair,i,d),sk),
  bool_implications_conjoin(bool_implications_conjoin(ni,logic_weaken(h,nd)),logic_weaken(h,nsk)));
 Theorem bound=fol_eq_rewrite_bounded(inside,logic_eq_symmetry(order),NULL);
 Symbol sum=term(c.add,sk,i);
 bound=fol_eq_rewrite_bounded(bound,arg(sets.In,logic_weaken(h,partition),sum,true),NULL);
 Theorem sumNatural=logic_and_left(use(named(&c,1,"natural-add-interval",sk,i),bool_implications_conjoin(logic_weaken(h,nsk),ni)));
 /* natSucc(succ(k))+i = succ(succ(k)+i). */
 Theorem index=arg(c.add,successor(&c,sk,logic_weaken(h,nsk)),i,false);
 index=qchain(index,arg(c.add,logic_eq_symmetry(use(named(&c,1,"int-succ-natural",sk,Y),logic_weaken(h,nsk))),i,false));
 index=qchain(index,under(h,exact(named(&c,1,"int-add-succ-left",sk,i))));
 index=qchain(index,use(named(&c,1,"int-succ-natural",sum,Y),sumNatural));
 Theorem value=under(h,proof_congruence(c.at,normal_cons(&c,a,l),proof_refl(term(c.add,unary(c.next,sk),i))));
 value=qchain(value,arg(c.at,index,word,true));
 value=qchain(value,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,a,l),sum),bound));
 Theorem newIndex=arg(c.add,successor(&c,k,logic_weaken(h,nk)),i,false);
 value=qchain(value,arg(c.at,logic_eq_symmetry(newIndex),unary(c.norm,l),true));
 value=qchain(qchain(under(h,fol_value(i,left)),value),under(h,proof_symm(fol_value(i,right))));
 value=fol_align_conclusion(value,eq_value(ctx_let(i,left),ctx_let(i,right)));
 Theorem pointwise=fol_all_intro(all,logic_curry(value));
 Theorem equal=use(proof_equation(fun_graph_congruence(s,domain,left,right)),pointwise);
 Theorem result=qchain(fol_object_congruence(count,term(c.graph,context.Bvar0,ctx_comp(left,ctx_keep(context.Tail)))),equal);
 Symbol lhs=term(c.graph,suffix_count(&c,word,sk),left),rhs=term(c.graph,domain,right);
 result=fol_align_conclusion(result,eq_value(lhs,rhs));
 fol_operators_end(scopes,12);return result;
}

static Theorem ordinal(Choices*c,Symbol n,Theorem nn){return logic_and_left(fol_rewrite(nn,opened(c->nat,n,n)));}
static Symbol prefix(Choices*c,Symbol l,Symbol k){
 return term(c->graph,k,term(c->at,ctx_lift(unary(c->norm,l)),context.Bvar0));
}
static Theorem prefix_valid(Choices*c,Symbol l,Symbol k,Theorem nk){
 return logic_and_left(use(list_truth(c->s,"list-graph-shape",k,term(c->at,ctx_lift(unary(c->norm,l)),context.Bvar0)),nk));
}
static Theorem prefix_cons(Choices*c,Symbol a,Symbol l,Symbol k,Theorem nk,Theorem bound){
 return use(list_truth(c->s,"list-prefix-graph-cons",term(boolean.Pair,a,l),k),bool_implications_conjoin(nk,bound));
}
static Symbol body(Choices*c,Symbol v,Symbol r,Symbol inside){
 Theorem d=opened(require_color_matching_choices(c->s),v,term(boolean.Pair,r,inside));
 return view(get_thm(d)->f,require_natural_or_fold(c->s)).y;
}
/* One summand of the semantic disjunction, translated past two ports.
 * The discarded odd position is dealt with by the Boolean consumer, not by
 * an invariant over an iterator. */
Theorem four_color_matching_choices_shift(DefinitionState*s){
 Choices c=setup(s);Symbol v=boolean.P0,rest=boolean.P1,w=unary(boolean.P0,rest),zr=unary(boolean.P1,rest),
  z=unary(boolean.P0,zr),r=unary(boolean.P1,zr),inside=unary(boolean.P0,Y),k=unary(boolean.P1,Y),
  tail=term(c.cons,z,r),word=term(c.cons,w,tail),n=unary(c.len,r),sk=unary(c.succ,k),ssk=unary(c.succ,sk),
  factor=require_color_matching_factor(s),cat=require_list_concat(s),append=require_color_code_append(s),
  rows=require_color_chord_rows_tail(s),parity=require_natural_parity(s),
  nextv=term(boolean.Pair,unary(boolean.P0,v),unary(boolean.P1,unary(boolean.P1,unary(boolean.P1,v)))),
  added=term(c.cons,w,term(c.cons,z,boolean.False)),nextInside=term(append,inside,added),g=set_in(k,n);
 const char*ls[]={"list-length-natural","list-cons-length","list-cons-valid","to-list-identity","to-list-idempotent",
  "list-cons-tail-value","list-prefix-graph-cons","list-graph-shape","list-cons-concat","list-concat-assoc","list-concat-empty-left","list-concat-normalized"};
 for(unsigned j=0;j<12;++j)(void)list_truth(s,ls[j],X,Y);
 const char*cs[]={"color-matching-suffix-cons","color-code-append-normalized","color-chord-rows-shift"};
 for(unsigned j=0;j<3;++j)(void)named(&c,0,cs[j],X,Y);
 (void)named(&c,1,"nat-parity-two-steps",X,Y);(void)named(&c,1,"to-nat-identity",X,Y);
 const char*ss[]={"nat-member","nat-successor","ordinal-subset-order","ordinal-successor-subset","ordinal-successor-comparison"};
 for(unsigned j=0;j<5;++j)(void)named(&c,2,ss[j],X,Y);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},
  {c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.add,0,2},{c.reverse,0,2},{require_to_nat(s),0,1},
  {factor,0,1},{cat,0,2},{append,0,2},{rows,0,2},{parity,0,1}};
 FolFold scopes[16];fol_operators_begin(scopes,16,ops);
 Theorem nn=logic_from_truth(g,list_truth(s,"list-length-natural",r,Y)),member=logic_assume(g),
  nk=use(named(&c,2,"nat-member",n,k),bool_implications_conjoin(nn,member)),nsk=number(&c,k,nk);
 Theorem ords=bool_implications_conjoin(ordinal(&c,k,nk),ordinal(&c,n,nn));
 Theorem subset=use(named(&c,2,"ordinal-subset-order",k,n),ords);
 subset=fol_eq_rewrite_bounded(logic_or_intro(member,eq_value(k,n),false),logic_eq_symmetry(subset),NULL);
 Theorem subsetNext=use(named(&c,2,"ordinal-successor-subset",k,n),ords);
 subsetNext=fol_eq_rewrite_bounded(subset,subsetNext,NULL);
 subsetNext=fol_eq_rewrite_bounded(subsetNext,arg(sets.Subset,under(g,proof_symm(size_cons(&c,z,r))),sk,true),NULL);
 Theorem memberNext=use(named(&c,2,"ordinal-successor-comparison",k,n),ords);
 memberNext=fol_eq_rewrite_bounded(member,logic_eq_symmetry(memberNext),NULL);
 memberNext=fol_eq_rewrite_bounded(memberNext,arg(sets.In,under(g,proof_symm(size_cons(&c,z,r))),sk,true),NULL);
 /* The observed mate and row shift are local to the two skipped ports. */
 Theorem mate=under(g,proof_congruence(c.at,normal_cons(&c,w,tail),proof_refl(ssk)));
 mate=qchain(mate,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,w,tail),sk),memberNext));
 mate=qchain(mate,under(g,proof_congruence(c.at,normal_cons(&c,z,r),proof_refl(sk))));
 mate=qchain(mate,use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,z,r),k),member));
 Theorem row=use(named(&c,0,"color-chord-rows-shift",unary(boolean.P1,v),sk),nsk);
 row=qchain(row,use(named(&c,0,"color-chord-rows-shift",unary(boolean.P1,unary(boolean.P1,v)),k),nk));
 row=map(boolean.P0,row);
 Theorem twice=map(c.next,successor(&c,k,nk));twice=qchain(twice,successor(&c,sk,nsk));
 Theorem even=qchain(logic_eq_symmetry(map(parity,twice)),under(g,exact(named(&c,1,"nat-parity-two-steps",k,Y))));
 even=map(boolean.Not,even);
 /* Prefix interval = two heads followed by the old prefix. */
 Theorem pref=prefix_cons(&c,w,tail,sk,nsk,subsetNext);
 pref=qchain(pref,arg(c.cons,prefix_cons(&c,z,r,k,nk,subset),w,true));
 Symbol p=prefix(&c,r,k);
 Theorem normp=use(list_truth(s,"to-list-identity",p,Y),prefix_valid(&c,r,k,nk));
 Theorem insideEq=arg(cat,pref,inside,true);
 Theorem small=under(g,list_equation(s,"list-cons-concat",term(boolean.Pair,w,term(c.cons,z,boolean.False)),p));
 small=qchain(small,arg(c.cons,under(g,list_equation(s,"list-cons-concat",term(boolean.Pair,z,boolean.False),p)),w,true));
 Theorem empty=under(g,list_equation(s,"list-concat-empty-left",p,Y));
 empty=qchain(empty,normp);
 small=qchain(small,arg(c.cons,arg(c.cons,empty,z,true),w,true));
 insideEq=qchain(insideEq,arg(cat,logic_eq_symmetry(small),inside,true));
 insideEq=qchain(insideEq,under(g,proof_symm(list_equation(s,"list-concat-assoc",term(boolean.Pair,inside,added),p))));
 Theorem appended=under(g,exact(named(&c,0,"color-code-append-normalized",inside,added)));
 insideEq=qchain(insideEq,arg(cat,logic_eq_symmetry(appended),p,false));
 insideEq=qchain(insideEq,arg(cat,logic_eq_symmetry(normp),unary(c.norm,nextInside),true));
 insideEq=qchain(insideEq,under(g,list_equation(s,"list-concat-normalized",nextInside,p)));
 insideEq=map(factor,insideEq);
 /* Suffix interval: the same local graph identity applied twice. */
 Theorem suffix=use(named(&c,0,"color-matching-suffix-cons",term(boolean.Pair,w,tail),sk),memberNext);
 suffix=qchain(suffix,use(named(&c,0,"color-matching-suffix-cons",term(boolean.Pair,z,r),k),member));
 suffix=map(factor,suffix);
 Symbol b=unary(boolean.P0,v);Theorem bit=map(boolean.P0,mate);
 Theorem same=logic_eq_congruence(boolean.Or,
  logic_eq_congruence(boolean.And,under(g,proof_refl(b)),bit),
  logic_eq_congruence(boolean.And,under(g,proof_refl(unary(boolean.Not,b))),map(boolean.Not,bit)));
 Theorem result=logic_eq_congruence(boolean.And,even,
  logic_eq_congruence(boolean.And,same,logic_eq_congruence(boolean.And,row,logic_eq_congruence(boolean.And,insideEq,suffix))));
 Symbol left=ctx_let(ssk,body(&c,v,word,inside)),right=ctx_let(k,body(&c,nextv,r,nextInside));
 result=fol_align_conclusion(result,eq_value(left,right));
 fol_operators_end(scopes,16);return result;
}

static Theorem natural_int(Choices*c,Symbol n,Theorem nn){
 return use(named(c,1,"to-int-identity",n,Y),use(named(c,1,"int-natural",n,Y),nn));
}
/* Remove the first point of an initial segment. Cancellation uses the
 * existing arithmetic interface, not a new induction over interval lengths. */
static Theorem reverse_first(Choices*c,Symbol n,Theorem nn){
 Symbol g=get_thm(nn)->x,sn=unary(c->succ,n),d=term(c->reverse,sn,boolean.False);
 Theorem ns=number(c,n,nn),zero=under(g,four_color_zero_successor_member(c->s,n));
 zero=qchain(logic_eq_symmetry(arg(sets.In,successor(c,n,nn),boolean.False,true)),zero);
 Theorem member=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(zero),NULL);
 Theorem premise=bool_implications_conjoin(ns,member);
 Theorem part=use(named(c,0,"color-reverse-index-partition",sn,boolean.False),premise);
 Theorem nd=logic_and_left(use(named(c,0,"color-reverse-index-bound",sn,boolean.False),premise));
 part=qchain(under(g,proof_congruence(c->add,proof_symm(arithmetic_successor_zero(c->s)),proof_refl(d))),part);
 part=qchain(part,arithmetic_natural_successor_add(c->s,nn));
 part=qchain(part,under(g,exact(named(c,1,"int-add-comm",n,boolean.True))));
 Theorem result=use(named(c,1,"int-add-cancel-left",term(boolean.Pair,d,n),boolean.True),part);
 return qchain(qchain(logic_eq_symmetry(natural_int(c,d,nd)),result),natural_int(c,n,nn));
}
static Theorem nat_zero_next(Choices*c){
 Theorem zero=logic_from_truth(boolean.True,named(c,2,"nat-zero",X,Y));
 return chain(exact(logic_close(successor(c,boolean.False,zero))),arithmetic_successor_zero(c->s));
}
static Symbol first_weight(Choices*c,Symbol v,Symbol w,Symbol k){
 Symbol b=unary(boolean.P0,v),d=unary(boolean.P0,w),
  same=term(boolean.Or,both(b,d),both(unary(boolean.Not,b),unary(boolean.Not,d)));
 return both(same,unary(boolean.P0,term(require_color_chord_rows_tail(c->s),unary(boolean.P1,v),k)));
}
Theorem four_color_matching_first_offset(DefinitionState*s){
 Choices c=setup(s);Symbol a=boolean.P0,l=boolean.P1,m=unary(boolean.P0,Y),k=unary(boolean.P1,Y),
  word=term(c.cons,a,l),n=unary(c.len,l),size=unary(c.len,word),sk=unary(c.succ,k),j=term(c.at,m,boolean.False),
  matching=require_noncrossing_matching(s),parity=require_natural_parity(s),normal=require_to_nat(s),
  g=both(both(unary(c.nat,k),term(matching,size,m)),eq_value(j,sk));
 (void)named(&c,0,"matching-first-split",X,Y);(void)named(&c,1,"nat-parity-step",X,Y);
 (void)named(&c,1,"to-nat-identity",X,Y);(void)named(&c,2,"ordinal-successor-comparison",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);(void)list_truth(s,"list-cons-length",X,Y);
 FolOperator ops[]={{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.nat,0,1},{c.succ,0,1},{c.next,0,1},
  {matching,0,2},{parity,0,1},{normal,0,1},{require_ordinal(s),0,1}};
 FolFold scopes[10];fol_operators_begin(scopes,10,ops);
 Theorem nk=logic_extract(g,unary(c.nat,k)),nn=logic_from_truth(g,list_truth(s,"list-length-natural",l,Y)),
  mate=logic_and_right(logic_assume(g));
 Theorem normalized=use(named(&c,1,"to-nat-identity",size,Y),logic_from_truth(g,list_truth(s,"list-length-natural",word,Y)));
 Theorem length=under(g,size_cons(&c,a,l));
 Theorem rawLength=under(g,list_equation(s,"list-cons-length",a,l));
 Theorem zero=qchain(arg(sets.In,qchain(normalized,rawLength),boolean.False,true),under(g,four_color_zero_successor_member(s,n)));
 Theorem member=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(zero),NULL);
 Theorem facts=logic_and_left(use(named(&c,0,"matching-first-split",term(boolean.Pair,size,m),Y),
  bool_implications_conjoin(logic_extract(g,term(matching,size,m)),member)));
 Theorem bound=logic_and_left(facts),odd=logic_and_right(facts);
 bound=fol_eq_rewrite_bounded(bound,arg(sets.In,mate,unary(normal,size),false),NULL);
 bound=fol_eq_rewrite_bounded(bound,arg(sets.In,qchain(normalized,length),sk,true),NULL);
 Theorem compare=use(named(&c,2,"ordinal-successor-comparison",k,n),bool_implications_conjoin(ordinal(&c,k,nk),ordinal(&c,n,nn)));
 bound=fol_eq_rewrite_bounded(bound,compare,NULL);
 Theorem step=qchain(map(parity,logic_eq_symmetry(successor(&c,k,nk))),under(g,exact(named(&c,1,"nat-parity-step",k,Y))));
 step=qchain(map(parity,mate),step);
 Theorem even=qchain(logic_eq_symmetry(step),odd);
 even=map(boolean.Not,even);
 even=qchain(qchain(under(g,proof_equation(proof_instantiate(boolean.involution,unary(parity,k),Y))),even),under(g,bool_evaluate(unary(boolean.Not,boolean.True))));
 Theorem result=bool_implications_conjoin(bound,even);
 fol_operators_end(scopes,10);return result;
}
static Symbol first_chord_at(Choices*c,Symbol word,Symbol j){
 Symbol ports=unary(c->norm,word);
 return ite(set_in(boolean.False,j),first_weight(c,term(c->at,ports,boolean.False),term(c->at,ports,j),
   term(c->reverse,j,boolean.False)),boolean.True);
}
static Symbol slice_at(Choices*c,Symbol word,Symbol count,Symbol offset){
 return term(c->graph,count,term(c->at,ctx_lift(unary(c->norm,word)),term(c->add,ctx_lift(offset),context.Bvar0)));
}
Theorem four_color_matching_cons_slices(DefinitionState*s){
 Choices c=setup(s);Symbol a=boolean.P0,l=boolean.P1,k=unary(boolean.P0,Y),b=unary(boolean.P1,Y),
  word=term(c.cons,a,l),n=unary(c.len,l),size=unary(c.len,word),sk=unary(c.succ,k),ssk=unary(c.succ,sk),
  g=both(set_in(k,n),both(unary(c.nat,b),eq_value(size,term(c.add,ssk,b))));
 const char*ls[]={"list-length-natural","list-cons-length","list-length-normalized","list-tail-prefix-graph"};
 for(unsigned i=0;i<4;++i)(void)list_truth(s,ls[i],X,Y);
 const char*cs[]={"color-matching-suffix-cons","color-reverse-index-partition","color-reverse-index-bound"};
 for(unsigned i=0;i<3;++i)(void)named(&c,0,cs[i],X,Y);
 const char*ss[]={"nat-member","nat-successor","ordinal-subset-order","ordinal-successor-comparison"};
 for(unsigned i=0;i<4;++i)(void)named(&c,2,ss[i],X,Y);
 const char*as[]={"to-nat-identity","int-add-cancel-left","int-natural","to-int-identity"};
 for(unsigned i=0;i<4;++i)(void)named(&c,1,as[i],X,Y);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},
  {c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.reverse,0,2},{c.add,0,2},{require_to_nat(s),0,1},{require_ordinal(s),0,1}};
 FolFold scopes[12];fol_operators_begin(scopes,12,ops);
 Theorem member=logic_and_left(logic_assume(g)),nb=logic_extract(g,unary(c.nat,b)),
  nn=logic_from_truth(g,list_truth(s,"list-length-natural",l,Y)),
  nw=logic_from_truth(g,list_truth(s,"list-length-natural",word,Y)),
  nk=use(named(&c,2,"nat-member",n,k),bool_implications_conjoin(nn,member)),nsk=number(&c,k,nk),
  sizeEq=logic_extract(g,eq_value(size,term(c.add,ssk,b)));
 Theorem ords=bool_implications_conjoin(ordinal(&c,k,nk),ordinal(&c,n,nn));
 Theorem subset=use(named(&c,2,"ordinal-subset-order",k,n),ords);
 Theorem included=logic_or_intro(member,eq_value(k,n),false);
 included=fol_eq_rewrite_bounded(included,logic_eq_symmetry(subset),NULL);
 Theorem inner=use(list_truth(s,"list-tail-prefix-graph",X,k),bool_implications_conjoin(nk,included));
 Theorem compare=use(named(&c,2,"ordinal-successor-comparison",k,n),ords);
 Theorem smember=fol_eq_rewrite_bounded(member,logic_eq_symmetry(compare),NULL);
 smember=fol_eq_rewrite_bounded(smember,arg(sets.In,logic_eq_symmetry(under(g,size_cons(&c,a,l))),sk,true),NULL);
 Theorem pair=bool_implications_conjoin(nw,smember);
 Symbol d=term(c.reverse,size,sk);
 Theorem nd=logic_and_left(use(named(&c,0,"color-reverse-index-bound",size,sk),pair)),
  part=use(named(&c,0,"color-reverse-index-partition",size,sk),pair);
 Theorem equal=use(named(&c,1,"int-add-cancel-left",term(boolean.Pair,d,b),ssk),qchain(part,sizeEq));
 equal=qchain(qchain(logic_eq_symmetry(natural_int(&c,d,nd)),equal),natural_int(&c,b,nb));
 Theorem count=qchain(logic_eq_symmetry(equal),under(g,proof_symm(proof_congruence(c.reverse,list_equation(s,"list-length-normalized",word,Y),proof_refl(sk)))));
 Theorem outer=fol_object_congruence(count,slice_at(&c,ctx_lift(word),context.Bvar0,ctx_lift(ssk)));
 Symbol countWord=suffix_count(&c,word,sk);
 outer=qchain(outer,fol_object_congruence(logic_eq_symmetry(successor(&c,sk,nsk)),slice_at(&c,ctx_lift(word),ctx_lift(countWord),context.Bvar0)));
 outer=qchain(outer,use(named(&c,0,"color-matching-suffix-cons",X,k),member));
 Theorem result=bool_implications_conjoin(inner,outer);
 fol_operators_end(scopes,12);return result;
}
Theorem four_color_matching_first_weight(DefinitionState*s){
 Choices c=setup(s);Symbol a=boolean.P0,l=boolean.P1,m=unary(boolean.P0,Y),k=unary(boolean.P1,Y),
  word=term(c.cons,a,l),sk=unary(c.succ,k),j=term(c.at,m,boolean.False),
  g=both(set_in(k,unary(c.len,l)),eq_value(j,sk)),chord=require_color_matching_chord(s),rows=require_color_chord_rows_tail(s);
 const char*ls[]={"list-length-natural","list-cons-valid","to-list-identity","list-cons-head","list-cons-tail-value"};
 for(unsigned i=0;i<5;++i)(void)list_truth(s,ls[i],X,Y);
 (void)named(&c,2,"nat-member",X,Y);(void)named(&c,2,"nat-successor",X,Y);
 (void)named(&c,0,"color-reverse-index-partition",X,Y);(void)named(&c,0,"color-reverse-index-bound",X,Y);
 (void)named(&c,1,"to-nat-identity",X,Y);(void)named(&c,1,"int-add-comm",X,Y);
 (void)named(&c,1,"int-add-cancel-left",X,Y);(void)named(&c,1,"int-natural",X,Y);(void)named(&c,1,"to-int-identity",X,Y);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.nat,0,1},{c.succ,0,1},
  {c.next,0,1},{c.reverse,0,2},{rows,0,2},{chord,0,2},{c.add,0,2},{require_to_nat(s),0,1}};
 FolFold scopes[12];fol_operators_begin(scopes,12,ops);
 Theorem member=logic_and_left(logic_assume(g)),mate=logic_and_right(logic_assume(g));
 Theorem nk=use(named(&c,2,"nat-member",unary(c.len,l),k),
  bool_implications_conjoin(logic_from_truth(g,list_truth(s,"list-length-natural",l,Y)),member));
 Theorem left=opened(chord,term(boolean.Pair,word,m),boolean.False);
 left=chain(left,fol_equal(get_thm(left)->f,first_chord_at(&c,word,j)));
 Theorem t=qchain(under(g,left),fol_object_congruence(mate,first_chord_at(&c,ctx_lift(word),context.Bvar0)));
 Theorem zero=qchain(logic_eq_symmetry(arg(sets.In,successor(&c,k,nk),boolean.False,true)),
  under(g,four_color_zero_successor_member(s,k)));
 Symbol value=first_weight(&c,term(c.at,unary(c.norm,word),boolean.False),term(c.at,unary(c.norm,word),sk),term(c.reverse,sk,boolean.False));
 Theorem select=fol_object_congruence(zero,ite(context.Bvar0,ctx_lift(value),boolean.True));
 select=qchain(select,under(g,ite_true(value,boolean.True)));
 t=qchain(t,select);
 Theorem head=chain(proof_congruence(c.at,normal_cons(&c,a,l),proof_refl(boolean.False)),list_equation(s,"list-cons-head",a,l));
 Theorem tail=qchain(under(g,proof_congruence(c.at,normal_cons(&c,a,l),proof_refl(sk))),
  use(list_truth(s,"list-cons-tail-value",term(boolean.Pair,a,l),k),member));
 Theorem w=fol_object_congruence(under(g,head),first_weight(&c,context.Bvar0,ctx_lift(term(c.at,unary(c.norm,word),sk)),ctx_lift(term(c.reverse,sk,boolean.False))));
 w=qchain(w,fol_object_congruence(tail,first_weight(&c,ctx_lift(a),context.Bvar0,ctx_lift(term(c.reverse,sk,boolean.False)))));
 w=qchain(w,fol_object_congruence(reverse_first(&c,k,nk),first_weight(&c,ctx_lift(a),ctx_lift(term(c.at,unary(c.norm,l),k)),context.Bvar0)));
 t=qchain(t,w);t=fol_align_conclusion(t,eq_value(term(chord,term(boolean.Pair,word,m),boolean.False),first_weight(&c,a,term(c.at,unary(c.norm,l),k),k)));
 fol_operators_end(scopes,12);return t;
}
static Theorem suffix_first(Choices*c,Symbol a,Symbol l){
 Symbol word=term(c->cons,a,l),n=unary(c->len,l),tail=require_list_tail(c->s);
 Theorem nn=logic_from_truth(boolean.True,list_truth(c->s,"list-length-natural",l,Y));
 Theorem size=chain(list_equation(c->s,"list-length-normalized",word,Y),size_cons(c,a,l));
 Theorem count=chain(proof_congruence(c->reverse,size,proof_refl(boolean.False)),exact(logic_close(reverse_first(c,n,nn))));
 Theorem t=proof_congruence(c->graph,count,proof_refl(suffix_body(c,word,boolean.False)));
 Theorem d=opened(tail,word,word);ThmBody call=view(get_thm(d)->f,c->graph);
 Theorem predecessor=chain(proof_diagonal_congruence(sets.Bigunion,size_cons(c,a,l)),
  exact(logic_close(use(named(c,2,"nat-successor-union",n,Y),nn))));
 d=chain(d,proof_congruence(c->graph,predecessor,proof_refl(call.y)));
 Theorem one=nat_zero_next(c);
 Theorem shifted=proof_congruence(c->add,proof_template_instantiate(one,ctx_lift(X),ctx_lift(Y)),proof_refl(context.Bvar0));
 /* Constants remain unchanged under the binder; align the exact small index. */
 shifted=chain(fol_equal(term(c->add,ctx_lift(unary(c->next,boolean.False)),context.Bvar0),get_thm(shifted)->out),shifted);
 Theorem values=proof_congruence(c->at,proof_refl(ctx_lift(unary(c->norm,word))),shifted);
 values=chain(chain(fol_equal(suffix_body(c,word,boolean.False),get_thm(values)->out),values),fol_equal(get_thm(values)->f,call.y));
 t=chain(t,proof_congruence(c->graph,proof_refl(n),values));
 t=chain(chain(t,proof_symm(d)),list_equation(c->s,"list-tail-cons",a,l));return t;
}
static Theorem empty_prefix(Choices*c,Symbol value){
 ThmBody call=view(value,c->graph);Theorem t=opened(c->graph,call.x,call.y);
 return chain(t,set_image_empty(view(get_thm(t)->f,sets.Image).y));
}
static Theorem first_branch(Choices*c,Symbol v,Symbol a,Symbol l,Symbol inside,Symbol p){
 Symbol factor=require_color_matching_factor(c->s),cat=require_list_concat(c->s),b=unary(boolean.P0,v);
 Theorem t=fol_value(boolean.False,p);ThmBody gate=view(get_thm(t)->f,boolean.And),
  branch=view(gate.y,boolean.And),weight=view(branch.y,boolean.And),products=view(weight.y,boolean.And);
 Theorem mate=chain(proof_congruence(c->at,normal_cons(c,a,l),proof_refl(boolean.False)),list_equation(c->s,"list-cons-head",a,l));
 Theorem bit=proof_diagonal_congruence(boolean.P0,mate);
 Theorem same=proof_congruence(boolean.Or,proof_congruence(boolean.And,proof_refl(b),bit),
  proof_congruence(boolean.And,proof_refl(unary(boolean.Not,b)),proof_diagonal_congruence(boolean.Not,bit)));
 ThmBody inner=view(view(products.x,factor).x,cat);
 Theorem prefix=empty_prefix(c,inner.y);
 Theorem pre=chain(proof_congruence(cat,proof_refl(inside),prefix),list_equation(c->s,"list-concat-empty-right",inside,Y));
 pre=chain(proof_diagonal_congruence(factor,pre),exact(named(c,0,"color-matching-factor-normalized",inside,Y)));
 Theorem suffix=chain(proof_diagonal_congruence(factor,suffix_first(c,a,l)),exact(named(c,0,"color-matching-factor-normalized",l,Y)));
 Theorem row=proof_diagonal_congruence(boolean.P0,exact(named(c,0,"color-chord-rows-zero",unary(boolean.P1,v),Y)));
 Theorem parity=chain(proof_diagonal_congruence(boolean.Not,exact(named(c,1,"nat-parity-zero",X,Y))),bool_evaluate(unary(boolean.Not,boolean.False)));
 Theorem result=proof_congruence(boolean.And,same,proof_congruence(boolean.And,row,proof_congruence(boolean.And,pre,suffix)));
 t=chain(t,proof_congruence(boolean.And,parity,result));Symbol value=get_thm(result)->f;
 t=chain(t,proof_equation(proof_instantiate(boolean.commutative,boolean.True,value)));
 return chain(t,proof_equation_symm(proof_instantiate(boolean.identity,value,Y)));
}
static Theorem odd_branch(Choices*c,Symbol p){
 Symbol parity=require_natural_parity(c->s);
 Theorem one=nat_zero_next(c);
 Theorem odd=chain(proof_diagonal_congruence(parity,proof_symm(one)),exact(named(c,1,"nat-parity-step",boolean.False,Y)));
 odd=chain(odd,proof_diagonal_congruence(boolean.Not,exact(named(c,1,"nat-parity-zero",X,Y))));
 Theorem zero=chain(proof_diagonal_congruence(boolean.Not,odd),bool_evaluate(unary(boolean.Not,unary(boolean.Not,boolean.False))));
 Theorem t=fol_value(boolean.True,p);ThmBody call=view(get_thm(t)->f,boolean.And);
 t=chain(t,proof_congruence(boolean.And,zero,proof_refl(call.y)));
 t=chain(t,proof_equation(proof_instantiate(boolean.commutative,boolean.False,call.y)));
 return chain(t,bool_and_false(call.y));
}
Theorem four_color_matching_choices_next(DefinitionState*s){
 Choices c=setup(s);Symbol v=boolean.P0,rest=boolean.P1,w=unary(boolean.P0,rest),zr=unary(boolean.P1,rest),
  z=unary(boolean.P0,zr),r=unary(boolean.P1,zr),inside=Y,tail=term(c.cons,z,r),word=term(c.cons,w,tail),
  n=unary(c.len,r),sn=unary(c.succ,n),choices=require_color_matching_choices(s),fold=require_natural_or_fold(s),
  append=require_color_code_append(s),factor=require_color_matching_factor(s),
  nextv=term(boolean.Pair,unary(boolean.P0,v),unary(boolean.P1,unary(boolean.P1,unary(boolean.P1,v)))),
  nextInside=term(append,inside,term(c.cons,w,term(c.cons,z,boolean.False)));
 const char*ls[]={"natural-or-fold-head","natural-or-fold-congruence","list-length-natural","list-length-normalized",
  "list-cons-length","list-cons-valid","to-list-identity","list-tail-cons","list-cons-head","list-concat-empty-right"};
 for(unsigned j=0;j<10;++j)(void)list_truth(s,ls[j],X,Y);
 const char*cs[]={"color-matching-choices-shift","color-reverse-index-partition","color-reverse-index-bound","color-chord-rows-zero","color-matching-factor-normalized"};
 for(unsigned j=0;j<5;++j)(void)named(&c,0,cs[j],X,Y);
 const char*as[]={"nat-parity-zero","nat-parity-step","to-nat-identity","int-add-comm","int-add-cancel-left","to-int-identity","int-natural"};
 for(unsigned j=0;j<7;++j)(void)named(&c,1,as[j],X,Y);
 (void)named(&c,2,"nat-zero",X,Y);(void)named(&c,2,"nat-successor",X,Y);(void)named(&c,2,"nat-successor-union",X,Y);
 (void)arithmetic_natural_successor_add(s,logic_assume(unary(c.nat,X)));
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},{c.nat,0,1},{c.succ,0,1},
  {c.next,0,1},{c.add,0,2},{c.reverse,0,2},{require_to_nat(s),0,1},{require_to_int(s),0,1},{factor,0,1},
  {require_list_concat(s),0,2},{append,0,2},{require_color_chord_rows_tail(s),0,2},{require_natural_parity(s),0,1},{fold,2,2}};
 FolFold scopes[18];fol_operators_begin(scopes,18,ops);
 Theorem nn=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",r,Y)),ns=number(&c,n,nn);
 Theorem size=chain(list_equation(s,"list-length-normalized",word,Y),size_cons(&c,w,tail));
 size=chain(size,proof_diagonal_congruence(c.succ,size_cons(&c,z,r)));
 Theorem t=opened(choices,v,term(boolean.Pair,word,inside));ThmBody call=view(get_thm(t)->f,fold);Symbol p=call.y;
 t=chain(t,proof_congruence(fold,size,proof_refl(p)));
 t=chain(t,exact(logic_close(use(list_truth(s,"natural-or-fold-head",sn,p),ns))));
 ThmBody disj=view(get_thm(t)->f,boolean.Or),fold1=view(disj.y,fold);
 Theorem second=exact(logic_close(use(list_truth(s,"natural-or-fold-head",n,fold1.y),nn)));
 ThmBody disj2=view(get_thm(second)->f,boolean.Or),fold2=view(disj2.y,fold);
 Theorem first=first_branch(&c,v,w,tail,inside,p);
 Theorem atSuccessorZero=fol_value(unary(c.succ,boolean.False),p);
 Theorem odd=chain(fol_value(boolean.False,fold1.y),proof_symm(atSuccessorZero));
 odd=chain(odd,proof_congruence(context.Let,arithmetic_successor_zero(s),proof_refl(p)));
 odd=chain(odd,odd_branch(&c,p));
 /* Use the exact bounded congruence contract, retaining its normalized bound. */
 Theorem right=opened(choices,nextv,term(boolean.Pair,r,nextInside));ThmBody rhs=view(get_thm(right)->f,fold);
 Theorem law=list_truth(s,"natural-or-fold-congruence",n,term(boolean.Pair,fold2.y,rhs.y));
 Symbol all=view(get_thm(proof_equation(law))->f,boolean.Impl).x,i=fol_witness(all,false),
  guard=both(boolean.True,set_in(i,unary(require_to_nat(s),n)));
 Theorem normalized=use(named(&c,1,"to-nat-identity",n,Y),nn);
 Theorem member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(guard)),arg(sets.In,logic_weaken(guard,normalized),i,true),NULL);
 Theorem shift=use(named(&c,0,"color-matching-choices-shift",X,term(boolean.Pair,inside,i)),member);
 shift=fol_align_conclusion(shift,eq_value(ctx_let(i,fold2.y),ctx_let(i,rhs.y)));
 Theorem equal=exact(logic_close(use(law,fol_all_intro(all,logic_curry(shift)))));
 right=chain(right,proof_congruence(fold,list_equation(s,"list-length-normalized",r,Y),proof_refl(rhs.y)));
 equal=chain(equal,proof_symm(right));
 second=chain(second,proof_congruence(boolean.Or,odd,equal));
 Symbol last=get_thm(equal)->f;
 second=chain(second,proof_trans(bool_or_commutative(boolean.False,last),bool_or_false(last)));
 t=chain(t,proof_congruence(boolean.Or,first,second));
 fol_operators_end(scopes,18);return t;
}

static Symbol below(Symbol a,Symbol b){return eq_value(term(boolean.Or,a,b),b);}
static Theorem member_union(Theorem member,Symbol a,Symbol b){
 Symbol x=view(get_thm(member)->y,sets.In).x;
 return logic_rewrite_reverse(logic_or_intro(member,set_in(x,b),false),set_union2_membership(x,a,b));
}
Theorem four_color_matching_cons_join(DefinitionState*s){
 Choices c=setup(s);Symbol v=boolean.P0,r=boolean.P1,k=unary(boolean.P0,Y),pieces=unary(boolean.P1,Y),
  mi=unary(boolean.P0,pieces),mo=unary(boolean.P1,pieces),word=term(c.cons,v,r),n=unary(c.len,r),size=unary(c.len,word),
  d=term(c.reverse,n,k),sk=unary(c.succ,k),j=term(c.add,boolean.True,k),sj=unary(c.succ,j),
  matching=require_noncrossing_matching(s),product=require_color_matching_product(s),shift=require_natural_shift(s),conj=require_graph_conjugate(s),
  edge=set_union2(set_singleton(term(boolean.Pair,boolean.False,j)),set_singleton(term(boolean.Pair,j,boolean.False))),
  inside=term(conj,term(shift,k,boolean.True),mi),outside=term(conj,term(shift,d,sj),mo),
  left=set_union2(edge,inside),m=set_union2(left,outside),
  small=both(term(matching,k,mi),term(matching,d,mo)),g=both(set_in(k,n),small);
 const char*cs[]={"matching-pair-reconstruction","color-matching-product-join","color-matching-first-weight","color-matching-cons-slices",
  "color-reverse-index-partition","color-reverse-index-bound"};
 for(unsigned i=0;i<6;++i)(void)named(&c,0,cs[i],X,Y);
 const char*ls[]={"list-length-natural","list-cons-length"};
 for(unsigned i=0;i<2;++i)(void)list_truth(s,ls[i],X,Y);
 const char*as[]={"to-nat-identity","int-add-comm","int-succ-natural","int-add-succ-left","natural-add-interval"};
 for(unsigned i=0;i<5;++i)(void)named(&c,1,as[i],X,Y);
 (void)named(&c,2,"nat-member",X,Y);(void)named(&c,2,"nat-successor",X,Y);(void)fun_apply_value(X,Y,X);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},
  {c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.reverse,0,2},{c.add,0,2},{require_to_nat(s),0,1},
  {matching,0,2},{product,0,2},{require_color_matching_chord(s),0,2},{c.integerNext,0,1},{shift,0,2},{conj,0,2},
  {require_permutation_on(s),0,2},{require_color_chord_rows_tail(s),0,2}};
 FolFold scopes[19];fol_operators_begin(scopes,19,ops);
 Theorem member=logic_and_left(logic_assume(g)),nn=logic_from_truth(g,list_truth(s,"list-length-natural",r,Y)),
  nk=use(named(&c,2,"nat-member",n,k),bool_implications_conjoin(nn,member)),nsk=number(&c,k,nk),
  premise=bool_implications_conjoin(nn,member),nd=logic_and_left(use(named(&c,0,"color-reverse-index-bound",n,k),premise)),
  partition=use(named(&c,0,"color-reverse-index-partition",n,k),premise),numbers=bool_implications_conjoin(nk,nd);
 Theorem length=qchain(under(g,size_cons(&c,v,r)),map(c.succ,logic_eq_symmetry(partition)));
 Symbol sum=term(c.add,sk,d);
 Theorem ns=logic_and_left(use(named(&c,1,"natural-add-interval",sk,d),bool_implications_conjoin(nsk,nd)));
 length=qchain(length,logic_eq_symmetry(use(named(&c,1,"int-succ-natural",sum,Y),ns)));
 length=qchain(length,under(g,proof_symm(exact(named(&c,1,"int-add-succ-left",sk,d)))));
 length=qchain(length,arg(c.add,use(named(&c,1,"int-succ-natural",sk,Y),nsk),d,false));
 Theorem succLeft=qchain(arithmetic_natural_successor_add(s,nk),under(g,exact(named(&c,1,"int-add-comm",k,boolean.True))));
 Theorem joinedLength=qchain(length,arg(c.add,map(c.succ,succLeft),d,false));
 Symbol sizes=term(boolean.Pair,k,d);
 Theorem matches=use(named(&c,0,"matching-pair-reconstruction",sizes,pieces),bool_implications_conjoin(numbers,logic_and_right(logic_assume(g))));
 matches=fol_eq_rewrite_bounded(matches,arg(matching,logic_eq_symmetry(joinedLength),m,false),NULL);
 matches=fol_align_conclusion(matches,term(matching,size,m));
 Theorem perm=logic_and_left(fol_rewrite(matches,opened(matching,size,m)));
 perm=fol_rewrite(perm,opened(require_permutation_on(s),unary(require_to_nat(s),size),m));
 Theorem inj=logic_and_left(perm),function=logic_and_left(fol_rewrite(inj,opened(require_injective_function(s),m,m)));
 function=fol_align_conclusion(function,fun_function(m));
 Symbol firstEdge=term(boolean.Pair,boolean.False,j);
 Theorem edgeMember=logic_from_truth(g,proof_symm(set_singleton_contains(firstEdge)));
 edgeMember=member_union(edgeMember,set_singleton(firstEdge),set_singleton(term(boolean.Pair,j,boolean.False)));
 edgeMember=member_union(edgeMember,edge,inside);edgeMember=member_union(edgeMember,left,outside);
 Theorem mate=use(proof_equation(fun_apply_value(m,boolean.False,j)),bool_implications_conjoin(function,edgeMember));
 Theorem application=opened(c.at,m,boolean.False);application=chain(application,fol_equal(get_thm(application)->f,fun_apply(m,boolean.False)));
 mate=qchain(qchain(under(g,application),mate),logic_eq_symmetry(succLeft));
 Theorem head=use(named(&c,0,"color-matching-first-weight",X,term(boolean.Pair,m,k)),bool_implications_conjoin(member,mate));
 Theorem result=use(named(&c,0,"color-matching-product-join",word,term(boolean.Pair,sizes,pieces)),
  bool_implications_conjoin(numbers,bool_implications_conjoin(logic_and_right(logic_assume(g)),joinedLength)));
 Theorem slices=use(named(&c,0,"color-matching-cons-slices",X,sizes),bool_implications_conjoin(member,bool_implications_conjoin(nd,length)));
 Theorem outerView=fol_object_congruence(map(c.succ,logic_eq_symmetry(succLeft)),slice_at(&c,ctx_lift(word),ctx_lift(d),context.Bvar0));
 Theorem inner=arg(product,logic_and_left(slices),mi,false),outer=arg(product,qchain(outerView,logic_and_right(slices)),mo,false);
 result=qchain(result,logic_eq_congruence(boolean.And,head,logic_eq_congruence(boolean.And,inner,outer)));
 fol_operators_end(scopes,19);return bool_implications_conjoin(matches,result);
}
/* These helpers operate on raw Boolean order, not rounded implication. */
static Theorem bound_replace(Theorem t,Theorem left,Theorem right){
 return qchain(logic_eq_symmetry(logic_eq_congruence(boolean.Or,left,right)),qchain(t,right));
}
static Theorem bound_and(Theorem t,Symbol c,bool second){
 Symbol g=get_thm(t)->x;ThmBody e=view(get_thm(t)->y,equality_axioms.Eq),v=view(e.x,boolean.Or);
 Symbol a=v.x,b=e.y,ca=second?both(c,a):both(a,c),cb=second?both(c,b):both(b,c),
  joined=second?both(c,term(boolean.Or,a,b)):both(term(boolean.Or,a,b),c),atoms[]={a,b,c};
 return qchain(under(g,boolean_equation(term(boolean.Or,ca,cb),joined,3,atoms)),arg(boolean.And,t,c,second));
}
static Theorem bound_chain(Theorem ab,Theorem bc){
 Symbol g=get_thm(ab)->x;ThmBody ae=view(get_thm(ab)->y,equality_axioms.Eq),be=view(get_thm(bc)->y,equality_axioms.Eq),
  av=view(ae.x,boolean.Or);
 Symbol a=av.x,b=ae.y,c=be.y;
 Theorem t=arg(boolean.Or,logic_eq_symmetry(bc),a,true);
 t=qchain(t,under(g,proof_symm(bool_or_associative(a,b,c))));
 return qchain(qchain(t,arg(boolean.Or,ab,c,false)),bc);
}
static Theorem factor_at(Choices*c,Symbol word,Symbol m,Theorem matching){
 Symbol g=get_thm(matching)->x,factor=unary(require_color_matching_factor(c->s),word);
 Theorem bounds=exact(named(c,0,"color-matching-factor-upper-bound",word,factor));
 Theorem all=logic_rewrite(under(g,bool_or_idempotent(factor)),bounds);
 return fol_apply_bounded(fol_all_eliminate(all,m),matching,NULL);
}
static Theorem choices_bound(Choices*c,Symbol v,Symbol r,Symbol p){
 Symbol op=require_color_matching_choices(c->s),word=unary(c->norm,r);
 Theorem openedChoice=opened(op,v,term(boolean.Pair,r,boolean.False));
 ThmBody fold=view(get_thm(openedChoice)->f,require_natural_or_fold(c->s));
 Theorem number=logic_from_truth(boolean.True,list_truth(c->s,"list-length-natural",word,Y));
 Theorem law=exact(logic_close(use(list_truth(c->s,"natural-or-fold-upper-bound",fold.x,term(boolean.Pair,p,fold.y)),number)));
 return chain(proof_congruence(equality_axioms.Eq,proof_congruence(boolean.Or,openedChoice,proof_refl(p)),proof_refl(p)),law);
}
static Theorem choices_at(Choices*c,Symbol v,Symbol r,Symbol k,Theorem member){
 Symbol op=require_color_matching_choices(c->s),choice=term(op,v,term(boolean.Pair,r,boolean.False)),g=get_thm(member)->x;
 Theorem all=logic_rewrite(under(g,bool_or_idempotent(choice)),choices_bound(c,v,r,choice));
 member=fol_eq_rewrite_bounded(member,arg(sets.In,under(g,proof_symm(list_equation(c->s,"list-length-normalized",r,Y))),k,true),NULL);
 return fol_apply_bounded(fol_all_eliminate(all,k),member,NULL);
}
/* Evaluate only a summand's small Boolean shell. All matching factors remain
 * folded; no matching is enumerated or unfolded here. */
static Theorem choice_raw(Choices*c,Symbol v,Symbol r,Symbol k){
 Symbol p=body(c,v,r,boolean.False),factor=require_color_matching_factor(c->s),cat=require_list_concat(c->s),
  wi=prefix(c,r,k),wo=term(c->graph,suffix_count(c,r,k),suffix_body(c,r,k)),
  weight=first_weight(c,v,term(c->at,unary(c->norm,r),k),k),
  fi=unary(factor,wi),fo=unary(factor,wo);
 Theorem value=fol_value(k,p);
 Symbol branch=both(weight,both(fi,fo)),raw=both(unary(boolean.Not,unary(require_natural_parity(c->s),k)),
  both(view(weight,boolean.And).x,both(view(weight,boolean.And).y,both(unary(factor,term(cat,boolean.False,wi)),fo))));
 value=chain(value,fol_equal(get_thm(value)->f,raw));
 Theorem normalized=chain(proof_diagonal_congruence(factor,list_equation(c->s,"list-concat-empty-left",wi,Y)),exact(named(c,0,"color-matching-factor-normalized",wi,Y)));
 Symbol gate=unary(boolean.Not,unary(require_natural_parity(c->s),k));
 Symbol same=view(weight,boolean.And).x,row=view(weight,boolean.And).y;
 Theorem factors=proof_congruence(boolean.And,normalized,proof_refl(fo));
 factors=proof_congruence(boolean.And,proof_refl(row),factors);
 factors=proof_congruence(boolean.And,proof_refl(same),factors);
 factors=proof_congruence(boolean.And,proof_refl(gate),factors);
 Theorem t=chain(value,factors);
 Symbol atoms[]={same,row,fi,fo};
 return chain(t,proof_congruence(boolean.And,proof_refl(gate),boolean_equation(both(same,both(row,both(fi,fo))),branch,4,atoms)));
}
static Theorem choice_even(Choices*c,Symbol v,Symbol r,Symbol k,Theorem even){
 Symbol g=get_thm(even)->x;Theorem raw=choice_raw(c,v,r,k);
 Symbol core=view(get_thm(raw)->f,boolean.And).y;
 Theorem parity=qchain(map(boolean.Not,even),under(g,bool_evaluate(unary(boolean.Not,boolean.False))));
 Theorem t=qchain(under(g,raw),arg(boolean.And,parity,core,false));
 return qchain(t,under(g,boolean_equation(both(boolean.True,core),core,1,&core)));
}

Theorem four_color_matching_factor_cons_bound(DefinitionState*s){
 Choices c=setup(s);Symbol v=boolean.P0,r=boolean.P1,word=term(c.cons,v,r),n=unary(c.len,word),
  factor=require_color_matching_factor(s),product=require_color_matching_product(s),matching=require_noncrossing_matching(s),
  choices=require_color_matching_choices(s),goal=term(choices,v,term(boolean.Pair,r,boolean.False));
 const char*cs[]={"color-matching-factor-upper-bound","color-matching-product-decomposition","color-matching-first-offset",
  "color-matching-first-weight","color-matching-cons-slices","color-matching-factor-normalized"};
 for(unsigned i=0;i<6;++i)(void)named(&c,0,cs[i],X,Y);
 const char*ls[]={"list-length-natural","list-cons-length","list-length-normalized","list-graph-shape","natural-or-fold-upper-bound","list-concat-empty-left"};
 for(unsigned i=0;i<6;++i)(void)list_truth(s,ls[i],X,Y);
 (void)named(&c,1,"to-nat-identity",X,Y);(void)named(&c,1,"int-add-comm",X,Y);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},
  {c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.reverse,0,2},{c.add,0,2},{require_to_nat(s),0,1},
  {matching,0,2},{factor,0,1},{product,0,2},{choices,0,2},{require_color_matching_chord(s),0,2},
  {require_natural_or_fold(s),2,2},{require_color_chord_rows_tail(s),0,2},{require_list_concat(s),0,2},{require_natural_parity(s),0,1}};
 FolFold scopes[20];fol_operators_begin(scopes,20,ops);
 Theorem universal=exact(named(&c,0,"color-matching-factor-upper-bound",word,goal));
 Symbol all=get_thm(universal)->f,m=fol_witness(all,false),g=both(boolean.True,term(matching,n,m));
 Theorem match=logic_and_right(logic_assume(g));
 Theorem zero=under(g,chain(proof_congruence(sets.In,proof_refl(boolean.False),list_equation(s,"list-cons-length",v,r)),four_color_zero_successor_member(s,unary(c.len,r))));
 Theorem nonempty=fol_eq_rewrite_bounded(logic_from_truth(g,proof_refl(boolean.True)),logic_eq_symmetry(zero),NULL);
 Theorem decomp=use(named(&c,0,"color-matching-product-decomposition",term(boolean.Pair,word,m),Y),bool_implications_conjoin(match,nonempty));
 Theorem parts=fol_exists_eliminate(decomp),valid=logic_and_left(parts),rest=logic_and_right(parts),
  numbers=logic_and_left(valid),small=logic_and_right(valid),sizes=logic_and_left(rest),weights=logic_and_right(rest);
 Symbol a=view(get_thm(logic_and_left(numbers))->y,c.nat).x,b=view(get_thm(logic_and_right(numbers))->y,c.nat).x,
  mi=view(get_thm(logic_and_left(small))->y,matching).y,mo=view(get_thm(logic_and_right(small))->y,matching).y;
 Theorem successorLeft=qchain(arithmetic_natural_successor_add(s,logic_and_left(numbers)),under(g,exact(named(&c,1,"int-add-comm",a,boolean.True))));
 Theorem first=qchain(logic_and_left(sizes),logic_eq_symmetry(successorLeft));
 Theorem offset=use(named(&c,0,"color-matching-first-offset",X,term(boolean.Pair,m,a)),
  bool_implications_conjoin(bool_implications_conjoin(logic_and_left(numbers),match),first));
 Theorem member=logic_and_left(offset),even=logic_and_right(offset),
  length=qchain(logic_and_right(sizes),arg(c.add,map(c.succ,logic_eq_symmetry(successorLeft)),b,false));
 Theorem slices=use(named(&c,0,"color-matching-cons-slices",X,term(boolean.Pair,a,b)),bool_implications_conjoin(member,bool_implications_conjoin(logic_and_right(numbers),length)));
 ThmBody eq=view(get_thm(weights)->y,equality_axioms.Eq),multiplication=view(eq.y,boolean.And),factors=view(multiplication.y,boolean.And),
  inner=view(factors.x,product),outer=view(factors.y,product),gi=view(inner.x,c.graph),go=view(outer.x,c.graph);
 Theorem ishape=use(list_truth(s,"list-graph-shape",a,gi.y),logic_and_left(numbers)),
  oshape=use(list_truth(s,"list-graph-shape",b,go.y),logic_and_right(numbers));
 Theorem imatch=fol_eq_rewrite_bounded(logic_and_left(small),arg(matching,logic_eq_symmetry(logic_and_right(ishape)),mi,false),NULL),
  omatch=fol_eq_rewrite_bounded(logic_and_right(small),arg(matching,logic_eq_symmetry(logic_and_right(oshape)),mo,false),NULL);
 Theorem ib=factor_at(&c,inner.x,mi,imatch),ob=factor_at(&c,outer.x,mo,omatch);
 Theorem nativeInner=logic_and_left(slices),nativeOuter=logic_and_right(slices);
 /* The inside slice is identical; only the outside offset has 1+a in place
  * of successor(a). Convert that scalar before asking for any term matching. */
 Theorem outerView=fol_object_congruence(map(c.succ,logic_eq_symmetry(successorLeft)),slice_at(&c,ctx_lift(word),ctx_lift(b),context.Bvar0));
 nativeOuter=qchain(outerView,nativeOuter);
 ib=bound_replace(ib,under(g,proof_refl(factors.x)),map(factor,nativeInner));
 ob=bound_replace(ob,under(g,proof_refl(factors.y)),map(factor,nativeOuter));
 Symbol fi=view(view(get_thm(ib)->y,equality_axioms.Eq).x,boolean.Or).y,
  fo=view(get_thm(ob)->y,equality_axioms.Eq).y;
 Theorem pairBound=bound_chain(bound_and(ib,factors.y,false),bound_and(ob,fi,true));
 Theorem total=bound_and(pairBound,multiplication.x,true);
 Theorem head=use(named(&c,0,"color-matching-first-weight",X,term(boolean.Pair,m,a)),bool_implications_conjoin(member,first));
 Symbol nativeFactors=both(fi,fo);
 total=bound_replace(total,logic_eq_symmetry(weights),arg(boolean.And,head,nativeFactors,false));
 Theorem candidate=choices_at(&c,v,r,a,member);
 candidate=bound_replace(candidate,choice_even(&c,v,r,a,even),under(g,proof_refl(goal)));
 Theorem point=bound_chain(total,candidate);
 point=fol_align_conclusion(point,below(term(product,word,m),goal));
 Theorem result=logic_rewrite(fol_all_intro(all,logic_curry(point)),proof_symm(universal));
 fol_operators_end(scopes,20);return logic_close(result);
}

/* Two applications of the weighted universal property replace a traversal
 * of pairs of matchings. The only graph argument is the semantic join law. */
Theorem four_color_matching_factor_cons(DefinitionState*s){
 Choices c=setup(s);Symbol v=boolean.P0,r=boolean.P1,word=term(c.cons,v,r),n=unary(c.len,r),
  factor=require_color_matching_factor(s),product=require_color_matching_product(s),matching=require_noncrossing_matching(s),
  choices=require_color_matching_choices(s),goal=unary(factor,word),choice=term(choices,v,term(boolean.Pair,r,boolean.False));
 const char*cs[]={"color-matching-factor-cons-bound","color-matching-factor-weighted-bound","color-matching-cons-join", "color-matching-factor-upper-bound",
  "color-matching-factor-normalized","color-reverse-index-bound"};
 for(unsigned i=0;i<6;++i)(void)named(&c,0,cs[i],X,Y);
 const char*ls[]={"list-length-natural","list-length-normalized","list-graph-shape","natural-or-fold-upper-bound","list-concat-empty-left"};
 for(unsigned i=0;i<5;++i)(void)list_truth(s,ls[i],X,Y);
 (void)named(&c,2,"nat-member",X,Y);
 FolOperator ops[]={{c.norm,0,1},{c.len,0,1},{c.cons,0,2},{c.at,0,2},{c.graph,2,2},
  {c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.reverse,0,2},{c.add,0,2},{require_to_nat(s),0,1},
  {matching,0,2},{factor,0,1},{product,0,2},{choices,0,2},{require_color_matching_chord(s),0,2},
  {require_natural_or_fold(s),2,2},{require_color_chord_rows_tail(s),0,2},{require_list_concat(s),0,2},{require_natural_parity(s),0,1}};
 FolFold scopes[20];fol_operators_begin(scopes,20,ops);
 Theorem choiceLaw=choices_bound(&c,v,r,goal);Symbol all=get_thm(choiceLaw)->f,k=fol_witness(all,false),
  normalizedN=unary(c.len,unary(c.norm,r)),g=both(boolean.True,set_in(k,normalizedN));
 Theorem member=fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),arg(sets.In,under(g,list_equation(s,"list-length-normalized",r,Y)),k,true),NULL);
 Theorem nn=logic_from_truth(g,list_truth(s,"list-length-natural",r,Y)),
  nk=use(named(&c,2,"nat-member",n,k),bool_implications_conjoin(nn,member)),
  nd=logic_and_left(use(named(&c,0,"color-reverse-index-bound",n,k),bool_implications_conjoin(nn,member)));
 Symbol wi=prefix(&c,r,k),wo=term(c.graph,suffix_count(&c,r,k),suffix_body(&c,r,k)),
  fi=unary(factor,wi),fo=unary(factor,wo),weight=first_weight(&c,v,term(c.at,unary(c.norm,r),k),k);
 Theorem count=under(g,proof_congruence(c.reverse,list_equation(s,"list-length-normalized",r,Y),proof_refl(k)));
 Theorem ndn=fol_eq_rewrite_bounded(nd,map(c.nat,logic_eq_symmetry(count)),NULL);
 Theorem ilen=logic_and_right(use(list_truth(s,"list-graph-shape",k,view(wi,c.graph).y),nk)),
  olen=logic_and_right(use(list_truth(s,"list-graph-shape",suffix_count(&c,r,k),view(wo,c.graph).y),ndn));
 olen=qchain(olen,count);
 Theorem outerLaw=exact(named(&c,0,"color-matching-factor-weighted-bound",wi,term(boolean.Pair,both(weight,fo),goal)));
 Symbol outerAll=get_thm(outerLaw)->f,mi=fol_witness(outerAll,false),h=both(g,term(matching,unary(c.len,wi),mi)),pi=term(product,wi,mi);
 Theorem innerLaw=exact(named(&c,0,"color-matching-factor-weighted-bound",wo,term(boolean.Pair,both(weight,pi),goal)));
 Symbol innerAll=get_thm(innerLaw)->f,mo=fol_witness(innerAll,false),local=both(h,term(matching,unary(c.len,wo),mo)),po=term(product,wo,mo);
 Theorem ma=fol_eq_rewrite_bounded(logic_extract(local,term(matching,unary(c.len,wi),mi)),arg(matching,logic_weaken(local,ilen),mi,false),NULL),
  mb=fol_eq_rewrite_bounded(logic_and_right(logic_assume(local)),arg(matching,logic_weaken(local,olen),mo,false),NULL);
 Theorem joined=use(named(&c,0,"color-matching-cons-join",X,term(boolean.Pair,k,term(boolean.Pair,mi,mo))),
  bool_implications_conjoin(logic_weaken(local,member),bool_implications_conjoin(ma,mb)));
 Theorem matchingFact=logic_and_left(joined),weighted=logic_and_right(joined);
 Symbol m=view(get_thm(matchingFact)->y,matching).y;
 Theorem bound=factor_at(&c,word,m,matchingFact);
 bound=bound_replace(bound,weighted,under(local,proof_refl(goal)));
 Symbol atoms[]={weight,pi,po};
 bound=bound_replace(bound,under(local,boolean_equation(both(weight,both(pi,po)),both(both(weight,pi),po),3,atoms)),under(local,proof_refl(goal)));
 bound=fol_align_conclusion(bound,below(both(both(weight,pi),po),goal));
 Theorem inner=logic_rewrite(fol_all_intro(innerAll,logic_curry(bound)),proof_symm(innerLaw));
 Symbol middleAtoms[]={weight,pi,fo};
 inner=bound_replace(inner,under(h,boolean_equation(both(both(weight,pi),fo),both(both(weight,fo),pi),3,middleAtoms)),under(h,proof_refl(goal)));
 Theorem outer=logic_rewrite(fol_all_intro(outerAll,logic_curry(inner)),proof_symm(outerLaw));
 Symbol outerAtoms[]={weight,fi,fo},core=both(weight,both(fi,fo));
 outer=bound_replace(outer,under(g,boolean_equation(both(both(weight,fo),fi),core,3,outerAtoms)),under(g,proof_refl(goal)));
 Theorem raw=choice_raw(&c,v,r,k);ThmBody gate=view(get_thm(raw)->f,boolean.And);
 Symbol leaf=get_thm(raw)->out,gateAtoms[]={gate.x,gate.y};
 Theorem less=under(g,boolean_equation(term(boolean.Or,get_thm(raw)->f,core),core,2,gateAtoms));
 less=bound_replace(less,under(g,proof_symm(raw)),under(g,proof_refl(core)));
 Theorem point=bound_chain(less,outer);
 point=fol_align_conclusion(point,below(leaf,goal));
 Theorem backward=logic_close(logic_rewrite(fol_all_intro(all,logic_curry(point)),proof_symm(choiceLaw)));
 Theorem ab=exact(named(&c,0,"color-matching-factor-cons-bound",X,Y)),ba=exact(backward);
 Theorem result=chain(chain(proof_symm(ba),bool_or_commutative(choice,goal)),ab);
 fol_operators_end(scopes,20);return result;
}
