#include "internal.h"
#include "structural-laws.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"

/* The structural evaluator keeps its small recurrence equations. Connect its
 * addition to the arithmetic library once, by induction on the first input.
 * The invariant also records naturalness of the result, so successor agreement
 * needs neither integer order nor another closure induction. */
typedef struct {DefinitionState*s;Symbol add,sum,nat,norm,succ,nsucc,is,rec;Theorem step;} AddProof;
static AddProof *active;
static Theorem chain(Theorem a,Theorem b) {
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out){Theorem match=fol_match(x.f,y.out);
  if(!match)theory_diagnose_terms("structural arithmetic view",x.f,y.out);
  theory_require(match!=0,"structural arithmetic view");a=proof_trans(a,match);}
 return proof_trans(a,b);
}
static Theorem exact(Theorem t) {
 t=proof_equation(t);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
}
static Theorem law(DefinitionState*s,const char*name,bool arithmetic,Symbol a,Symbol b) {
 const DefinitionChallenge*c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem guarded(Theorem t,Symbol guard){return logic_from_truth(guard,proof_equation(t));}
static Theorem geq(Theorem t,Symbol guard){return guarded(eq_introduce(t),guard);}
static Theorem apply(Theorem rule,Theorem fact) {
 ThmBody p=view(get_thm(rule)->f,boolean.Impl);
 fact=fol_align_conclusion(fact,p.x);
 return logic_apply(guarded(rule,get_thm(fact)->x),fact);
}
static Theorem transport(Theorem eq,Symbol op){return fol_object_congruence(eq,unary(op,context.Bvar0));}
static Theorem normalize(AddProof*p,Theorem number){
 Symbol n=view(get_thm(number)->y,p->nat).x;
 return apply(law(p->s,"to-nat-identity",true,n,Y),number);
}
static Theorem natural_step(Symbol n,Theorem number,Theorem hypothesis) {
 AddProof*p=active;Symbol g=get_thm(number)->x,next=unary(p->succ,n);
 Theorem oldnumber=logic_and_left(hypothesis),oldvalue=logic_and_right(hypothesis);
 Symbol old=view(get_thm(oldnumber)->y,p->nat).x;
 ThmBody inputs=view(old,p->add);
 Theorem def=opened(p->add,next,inputs.y),olddef=opened(p->add,n,inputs.y);
 ThmBody rec=view(get_thm(def)->f,p->rec),args=view(rec.x,boolean.Pair);
 Theorem step=proof_equation(proof_template_instantiate(p->step,term(boolean.Pair,args.x,n),rec.y));
 Theorem value=apply(step,number);ThmBody equality=view(get_thm(value)->y,equality_axioms.Eq),let=view(equality.y,context.Let);
 Theorem evaluated=fol_value(let.x,let.y);

 evaluated=chain(evaluated,proof_diagonal_congruence(p->nsucc,proof_symm(olddef)));
 evaluated=chain(evaluated,opened(p->nsucc,old,old));
 value=logic_rewrite(value,proof_congruence(equality_axioms.Eq,proof_symm(def),evaluated));
 value=logic_eq_transitive(value,transport(normalize(p,oldnumber),p->succ));
 // The recurrence output is the successor of its preceding natural value.
 Theorem closed=apply(law(p->s,"nat-successor",false,old,Y),oldnumber);
 closed=logic_eq_rewrite(closed,transport(logic_eq_symmetry(value),p->nat));
 // Compare with integer addition's already proved successor equation.
 Theorem previous=apply(law(p->s,"int-succ-natural",true,old,Y),oldnumber);
 value=logic_eq_transitive(value,logic_eq_symmetry(previous));
 value=logic_eq_transitive(value,transport(oldvalue,p->is));
 Symbol seed=unary(p->norm,inputs.y);
 Theorem sumstep=guarded(law(p->s,"int-add-succ-left",true,n,seed),g);
 Theorem integerstep=apply(law(p->s,"int-succ-natural",true,n,Y),number);
 Theorem sumview=fol_object_congruence(integerstep,term(p->sum,context.Bvar0,ctx_lift(seed)));
 value=logic_eq_transitive(value,logic_eq_symmetry(sumstep));
 value=logic_eq_transitive(value,sumview);
 return bool_implications_conjoin(closed,value);
}
static Theorem build_add(void*data) {
 DefinitionState*s=data;AddProof p={.s=s};p.add=four_color_structure_require(s,SC_ADD);p.sum=require_integer_add(s);
 p.nat=require_natural(s);p.norm=require_to_nat(s);p.succ=require_successor(s);p.nsucc=require_natural_successor(s);
 p.is=require_integer_successor(s);p.rec=require_natural_recursion(s);
 p.step=law(s,"nat-recursion-successor",false,X,Y);
 const char*as[]={"int-add-zero-left","int-add-succ-left","int-succ-natural","to-nat-identity","to-nat-closed","int-natural","to-int-identity"};
 for(size_t i=0;i<sizeof(as)/sizeof(*as);++i)(void)law(s,as[i],true,X,Y);
 (void)law(s,"nat-weak-induction",false,X,Y);(void)law(s,"nat-successor",false,X,Y);
 Theorem zero=four_color_structural_law(s,"add-zero",term(p.add,boolean.False,Y),unary(p.norm,Y));
 FolOperator ops[]={{p.add,0,2},{p.sum,0,2},{p.nat,0,1},{p.norm,0,1},{p.succ,0,1},{p.nsucc,0,1},{p.is,0,1},{p.rec,2,2}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);
 Symbol seed=unary(p.norm,Y);
 Theorem number=fol_align_conclusion(guarded(law(s,"to-nat-closed",true,Y,Y),boolean.True),unary(p.nat,seed));
 Theorem integer=apply(law(s,"int-natural",true,seed,Y),number);
 Theorem normal=exact(logic_close(apply(law(s,"to-int-identity",true,seed,Y),integer)));
 Theorem sumzero=chain(exact(law(s,"int-add-zero-left",true,seed,Y)),normal);
 Theorem basevalue=chain(zero,proof_symm(sumzero));
 Theorem basenumber=logic_rewrite(number,proof_diagonal_congruence(p.nat,proof_symm(zero)));
 Theorem base=logic_close(bool_implications_conjoin(basenumber,geq(basevalue,boolean.True)));
 Symbol b=context.Bvar0,free=ctx_lift(Y),v=term(p.add,b,free);
 Symbol predicate=both(unary(p.nat,v),eq_value(v,term(p.sum,b,unary(p.norm,free))));
 AddProof*saved=active;active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,base,natural_step,p.sum);active=saved;
 Theorem at=fol_all_eliminate(guarded(all,boolean.True),X);
 Theorem assumed=logic_assume(unary(p.nat,X));
 at=guarded(logic_close(at),get_thm(assumed)->x);
 Theorem result=logic_and_right(logic_apply(at,assumed));
 fol_operators_end(folds,8);
 return proof_equation(result);
}
/* Natural(x) => structureAdd(x,y) = intAdd(x,toNat(y)). */
Theorem four_color_add_natural(DefinitionState*s,Symbol x,Symbol y) {
 Symbol add=four_color_structure_require(s,SC_ADD),sum=require_integer_add(s),nat=require_natural(s),norm=require_to_nat(s);
 fol_prove_unary(nat);fol_prove_unary(norm);
 Symbol formula=term(boolean.Impl,unary(nat,X),eq_value(term(add,X,Y),term(sum,X,unary(norm,Y))));
 Theorem t=lemma_require("lemma.fourcolor.arithmetic.add-natural.v1",(ThmBody){boolean.True,formula,X,Y},build_add,s);
 return proof_equation(proof_template_instantiate(t,x,y));
}
Theorem four_color_length_concat(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol len=require_list_length(s),sum=require_integer_add(s),a=unary(len,X),b=unary(len,Y);
 Theorem bridge=four_color_add_natural(s,a,b);
 Theorem number=guarded(list_truth(s,"list-length-natural",X,Y),boolean.True);
 Theorem equality=exact(logic_close(apply(bridge,number)));
 Theorem norm=exact(logic_close(apply(law(s,"to-nat-identity",true,b,Y),guarded(list_truth(s,"list-length-natural",Y,Y),boolean.True))));
 equality=chain(equality,proof_congruence(sum,proof_refl(a),norm));
 Theorem out=chain(list_equation(s,"list-concat-length",X,Y),proof_symm(equality));
 out=chain(fol_equal(lhs,get_thm(out)->out),out);return chain(out,fol_equal(get_thm(out)->f,rhs));
}

/* The second recurrence has a fixed point at zero: bigunion(0)=0. */
typedef struct {DefinitionState*s;Symbol sub,rec,succ,big;Theorem step,empty;} SubtractProof;
static SubtractProof *zero_active;
/* The semantic step of truncated subtraction, shared by both inductions.
 * The previous iterate stays folded; this is constant-size preparation. */
static Theorem subtract_step(SubtractProof*p,Symbol seed,Symbol n,Theorem number) {
 Theorem def=opened(p->sub,seed,unary(p->succ,n));
 Theorem old=opened(p->sub,seed,n);
 ThmBody rec=view(get_thm(def)->f,p->rec),args=view(rec.x,boolean.Pair);
 Theorem step=proof_equation(proof_template_instantiate(p->step,term(boolean.Pair,args.x,n),rec.y));
 Theorem value=apply(step,number);ThmBody eq=view(get_thm(value)->y,equality_axioms.Eq),let=view(eq.y,context.Let);
 Theorem evaluated=fol_value(let.x,let.y);
 evaluated=chain(evaluated,proof_diagonal_congruence(p->big,proof_symm(old)));
 return logic_rewrite(value,proof_congruence(equality_axioms.Eq,proof_symm(def),evaluated));
}
static Theorem zero_step(Symbol n,Theorem number,Theorem hypothesis) {
 SubtractProof*p=zero_active;Symbol g=get_thm(number)->x;
 Theorem value=subtract_step(p,boolean.False,n,number);
 value=logic_eq_transitive(value,transport(hypothesis,p->big));
 return logic_eq_transitive(value,geq(p->empty,g));
}
static Theorem build_zero(void*data) {
 DefinitionState*s=data;SubtractProof p={.s=s};p.sub=four_color_structure_require(s,SC_SUB);
 p.rec=require_natural_recursion(s);p.succ=require_successor(s);p.big=sets.Bigunion;
 p.step=law(s,"nat-recursion-successor",false,X,Y);p.empty=set_bigunion_empty();
 (void)law(s,"nat-weak-induction",false,X,Y);
 Symbol norm=require_to_nat(s),nat=require_natural(s);
 Theorem zero=four_color_structural_law(s,"subtract-zero",term(p.sub,X,boolean.False),unary(norm,X));
 zero=proof_equation(proof_template_instantiate(zero,boolean.False,Y));
 Theorem normal=four_color_structural_law(s,"nat-normal-zero",unary(norm,boolean.False),boolean.False);
 zero=chain(zero,normal);
 FolOperator ops[]={{p.sub,0,2},{p.rec,2,2},{p.big,0,1},{nat,0,1},{norm,0,1}};FolFold folds[5];
 fol_operators_begin(folds,5,ops);
 Symbol predicate=eq_value(term(p.sub,boolean.False,context.Bvar0),boolean.False);
 SubtractProof*saved=zero_active;zero_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(zero)),zero_step,norm);zero_active=saved;
 Theorem result=logic_close(fol_all_eliminate(guarded(all,boolean.True),X));
 fol_operators_end(folds,5);return proof_equation(result);
}
Theorem four_color_subtract_from_zero(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol sub=four_color_structure_require(s,SC_SUB),nat=require_natural(s),norm=require_to_nat(s),succ=require_natural_successor(s);
 fol_prove_unary(nat);fol_prove_unary(norm);fol_prove_unary(succ);
 Symbol formula=term(boolean.Impl,unary(nat,X),eq_value(term(sub,boolean.False,X),boolean.False));
 Theorem rule=lemma_require("lemma.fourcolor.arithmetic.subtract-from-zero.v1",(ThmBody){boolean.True,formula,X,Y},build_zero,s);
 ThmBody input=view(lhs,sub);Symbol n=unary(norm,Y);
 Theorem number=guarded(law(s,"to-nat-closed",true,Y,Y),boolean.True);
 Theorem next=apply(law(s,"nat-successor",false,n,Y),number);
 next=logic_rewrite(next,proof_diagonal_congruence(nat,proof_symm(opened(succ,Y,Y))));
 rule=proof_equation(proof_template_instantiate(rule,input.y,Y));
 Theorem result=exact(logic_close(apply(rule,next)));
 return chain(chain(fol_equal(lhs,get_thm(result)->out),result),fol_equal(get_thm(result)->f,rhs));
}


/* For natural n, sub(natSucc(X),ordSucc(n))=sub(toNat(X),n).
 * At zero use union(ordSucc(toNat(X)))=toNat(X); each subsequent step
 * applies the same unary operation to both sides of the induction hypothesis. */
static SubtractProof *successor_active;
static Theorem subtract_successor_step(Symbol n,Theorem number,Theorem hypothesis) {
 SubtractProof*p=successor_active;Symbol norm=require_to_nat(p->s),su=require_natural_successor(p->s);
 Theorem nextnumber=apply(law(p->s,"nat-successor",false,n,Y),number);
 Theorem left=subtract_step(p,unary(su,X),unary(p->succ,n),nextnumber);
 left=logic_eq_transitive(left,transport(hypothesis,p->big));
 Theorem right=subtract_step(p,unary(norm,X),n,number);
 return logic_eq_transitive(left,logic_eq_symmetry(right));
}
static Theorem subtract_initial(DefinitionState*s,Symbol sub,Symbol norm,Symbol seed) {
 Theorem t=four_color_structural_law(s,"subtract-zero",term(sub,X,boolean.False),unary(norm,X));
 return proof_equation(proof_template_instantiate(t,seed,Y));
}
static Theorem build_subtract_successors(void*data) {
 DefinitionState*s=data;SubtractProof p={.s=s};p.sub=four_color_structure_require(s,SC_SUB);
 p.rec=require_natural_recursion(s);p.succ=require_successor(s);p.big=sets.Bigunion;
 p.step=law(s,"nat-recursion-successor",false,X,Y);
 Symbol norm=require_to_nat(s),su=require_natural_successor(s),nat=require_natural(s),n=unary(norm,X),sx=unary(su,X);
 Theorem number=guarded(law(s,"to-nat-closed",true,X,Y),boolean.True);
 Theorem predecessor=exact(logic_close(apply(law(s,"nat-successor-union",false,n,Y),number)));
 predecessor=chain(proof_diagonal_congruence(p.big,opened(su,X,X)),predecessor);
 Theorem normalized=four_color_structural_law(s,"nat-normal-successor",unary(norm,sx),sx);
 Theorem left=chain(subtract_initial(s,p.sub,norm,sx),normalized);
 left=chain(proof_diagonal_congruence(p.big,left),predecessor);
 Theorem right=chain(subtract_initial(s,p.sub,norm,n),exact(law(s,"to-nat-idempotent",true,X,Y)));
 Theorem zero=guarded(law(s,"nat-zero",false,X,Y),boolean.True);
 (void)law(s,"nat-weak-induction",false,X,Y);(void)law(s,"nat-successor",false,X,Y);
 FolOperator ops[]={{p.sub,0,2},{p.rec,2,2},{p.big,0,1},{nat,0,1},{norm,0,1},{su,0,1},{p.succ,0,1}};FolFold folds[7];
 fol_operators_begin(folds,7,ops);
 Theorem base=exact(logic_close(subtract_step(&p,sx,boolean.False,zero)));
 base=chain(chain(base,left),proof_symm(right));
 Symbol b=context.Bvar0,free=ctx_lift(X);
 Symbol predicate=eq_value(term(p.sub,unary(su,free),unary(p.succ,b)),term(p.sub,unary(norm,free),b));
 SubtractProof*saved=successor_active;successor_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(eq_introduce(base)),subtract_successor_step,norm);successor_active=saved;
 Theorem result=logic_close(fol_all_eliminate(guarded(all,boolean.True),Y));
 fol_operators_end(folds,7);return proof_equation(result);
}
Theorem four_color_subtract_successors(DefinitionState*s,Symbol lhs,Symbol rhs) {
 Symbol sub=four_color_structure_require(s,SC_SUB),nat=require_natural(s),norm=require_to_nat(s),su=require_natural_successor(s),succ=require_successor(s);
 fol_prove_unary(nat);fol_prove_unary(norm);fol_prove_unary(su);fol_prove_unary(succ);
 Symbol formula=term(boolean.Impl,unary(nat,Y),eq_value(term(sub,unary(su,X),unary(succ,Y)),term(sub,unary(norm,X),Y)));
 Theorem rule=lemma_require("lemma.fourcolor.arithmetic.subtract-successors.v1",(ThmBody){boolean.True,formula,X,Y},build_subtract_successors,s);
 rule=proof_equation(proof_template_instantiate(rule,X,unary(norm,Y)));
 Theorem number=guarded(law(s,"to-nat-closed",true,Y,Y),boolean.True);
 Theorem result=exact(logic_close(apply(rule,number)));
 Theorem input=proof_congruence(sub,proof_refl(unary(su,X)),opened(su,Y,Y));
 result=chain(input,result);
 return chain(chain(fol_equal(lhs,get_thm(result)->out),result),fol_equal(get_thm(result)->f,rhs));
}

/* Cancel a natural prefix in the evaluator's truncated subtraction. Keeping
 * this as one generic theorem avoids redoing the recursion for each lookup. */
typedef struct {DefinitionState*s;Symbol sub,sum,nat,norm,succ,su,is;Theorem cancel;} DifferenceProof;
static DifferenceProof *difference_active;
static Theorem difference_normal(DifferenceProof*p,Theorem number) {
 Symbol n=view(get_thm(number)->y,p->nat).x;
 return apply(law(p->s,"to-nat-identity",true,n,Y),number);
}
static Theorem difference_succ(DifferenceProof*p,Theorem number) {
 Symbol n=view(get_thm(number)->y,p->nat).x,g=get_thm(number)->x;
 Theorem t=geq(opened(p->su,n,n),g);
 return logic_eq_transitive(t,transport(difference_normal(p,number),p->succ));
}
static Theorem difference_step(Symbol n,Theorem number,Theorem hypothesis) {
 DifferenceProof*p=difference_active;Symbol k=X,g=both(get_thm(number)->x,unary(p->nat,k)),sum=term(p->sum,n,k);
 Theorem nn=logic_weaken(g,number),nk=logic_extract(g,unary(p->nat,k));
 Theorem ns=logic_and_left(apply(law(p->s,"natural-add-interval",true,n,k),bool_implications_conjoin(nn,nk)));
 ns=fol_align_conclusion(ns,unary(p->nat,sum));
 Theorem dn=difference_normal(p,nn),ds=difference_normal(p,ns);
 Theorem sn=difference_succ(p,nn),ss=difference_succ(p,ns);
 Theorem cancel=geq(proof_equation(proof_template_instantiate(p->cancel,sum,n)),g);
 Theorem inputs=fol_object_congruence(ss,term(p->sub,context.Bvar0,ctx_lift(unary(p->su,n))));
 inputs=logic_eq_transitive(inputs,fol_object_congruence(sn,term(p->sub,ctx_lift(unary(p->succ,sum)),context.Bvar0)));
 cancel=logic_eq_transitive(logic_eq_symmetry(inputs),cancel);
 Theorem normal=fol_object_congruence(ds,term(p->sub,context.Bvar0,ctx_lift(unary(p->norm,n))));
 normal=logic_eq_transitive(normal,fol_object_congruence(dn,term(p->sub,ctx_lift(sum),context.Bvar0)));
 cancel=logic_eq_transitive(cancel,normal);
 Theorem ni=apply(law(p->s,"int-succ-natural",true,n,Y),nn);
 Theorem si=apply(law(p->s,"int-succ-natural",true,sum,Y),ns);
 Theorem addstep=exact(law(p->s,"int-add-succ-left",true,n,k));
 Theorem fold=proof_symm(opened(p->sum,n,k));
 if(get_thm(addstep)->f!=unary(p->is,sum))
  addstep=chain(addstep,proof_diagonal_congruence(p->is,fold));
 Theorem step=fol_object_congruence(logic_eq_symmetry(ni),term(p->sum,context.Bvar0,ctx_lift(k)));
 step=logic_eq_transitive(logic_eq_transitive(step,geq(addstep,g)),si);
 step=fol_object_congruence(step,term(p->sub,context.Bvar0,ctx_lift(unary(p->succ,n))));
 Theorem ih=logic_apply(logic_weaken(g,hypothesis),nk);
 return logic_curry(logic_eq_transitive(logic_eq_transitive(step,cancel),ih));
}
static Theorem build_subtract_sum(void*data) {
 DefinitionState*s=data;DifferenceProof p={.s=s};p.sub=four_color_structure_require(s,SC_SUB);p.sum=require_integer_add(s);
 p.nat=require_natural(s);p.norm=require_to_nat(s);p.succ=require_successor(s);p.su=require_natural_successor(s);p.is=require_integer_successor(s);
 p.cancel=four_color_structural_law(s,"subtract-successors",term(p.sub,unary(p.su,X),unary(p.su,Y)),term(p.sub,unary(p.norm,X),unary(p.norm,Y)));
 const char*deps[]={"natural-add-interval","int-add-zero-left","int-add-succ-left","int-succ-natural","int-natural","to-int-identity","to-nat-identity"};
 for(size_t i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)law(s,deps[i],true,X,Y);
 (void)law(s,"nat-weak-induction",false,X,Y);
 FolOperator ops[]={{p.sub,0,2},{p.sum,0,2},{p.nat,0,1},{p.norm,0,1},{p.succ,0,1},{p.su,0,1},{p.is,0,1}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 Symbol g=unary(p.nat,X);Theorem nx=logic_assume(g);
 Theorem ix=apply(law(s,"int-natural",true,X,Y),nx);
 Theorem value=logic_eq_transitive(guarded(law(s,"int-add-zero-left",true,X,Y),g),apply(law(s,"to-int-identity",true,X,Y),ix));
 Theorem base=fol_object_congruence(value,term(p.sub,context.Bvar0,boolean.False));
 base=logic_eq_transitive(base,geq(subtract_initial(s,p.sub,p.norm,X),g));
 /* A bare unary symbol and its explicit X,X application need a
  * proved view conversion when a saved formula retains the latter. */
 Theorem normalbase=difference_normal(&p,nx);
 ThmBody be=view(get_thm(base)->y,equality_axioms.Eq),ne=view(get_thm(normalbase)->y,equality_axioms.Eq);
 normalbase=logic_rewrite(normalbase,proof_congruence(equality_axioms.Eq,fol_equal(ne.x,be.y),proof_refl(ne.y)));
 base=logic_eq_transitive(base,normalbase);
 Symbol b=context.Bvar0,k=ctx_lift(X),predicate=term(boolean.Impl,unary(p.nat,k),eq_value(term(p.sub,term(p.sum,b,k),b),k));
 DifferenceProof*saved=difference_active;difference_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,proof_equation(base),difference_step,p.sum);difference_active=saved;
 Symbol guard=both(unary(p.nat,X),unary(p.nat,Y));
 Theorem at=fol_all_eliminate(guarded(all,guard),Y);
 at=logic_apply(at,logic_extract(guard,unary(p.nat,Y)));at=logic_apply(at,logic_extract(guard,unary(p.nat,X)));
 fol_operators_end(folds,7);return proof_equation(at);
}
Theorem four_color_subtract_sum(DefinitionState*s,Symbol prefix,Symbol remainder) {
 Symbol sub=four_color_structure_require(s,SC_SUB),sum=require_integer_add(s),nat=require_natural(s);
 fol_prove_unary(nat);fol_prove_unary(require_to_nat(s));
 Symbol formula=term(boolean.Impl,both(unary(nat,X),unary(nat,Y)),eq_value(term(sub,term(sum,Y,X),Y),X));
 Theorem t=lemma_require("lemma.fourcolor.arithmetic.subtract-sum.v1",(ThmBody){boolean.True,formula,X,Y},build_subtract_sum,s);
 return proof_equation(proof_template_instantiate(t,remainder,prefix));
}

/* Remaining distance strictly before an endpoint. Reuse natural remainders
 * and prefix cancellation; no second subtraction induction is needed. */
static Theorem difference_chain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,geq(fol_equal(x.y,y.x),get_thm(a)->x));
 return logic_eq_transitive(a,b);
}
static Theorem difference_rewrite(Theorem fact,Theorem equality){
 return logic_eq_rewrite(fol_align_conclusion(fact,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}
static Theorem natural_successor_view(DefinitionState*s,Symbol a,Theorem na){
 Symbol su=require_natural_successor(s),succ=require_successor(s),g=get_thm(na)->x;
 Theorem t=geq(opened(su,a,a),g);
 return difference_chain(t,fol_object_congruence(apply(law(s,"to-nat-identity",true,a,Y),na),unary(succ,context.Bvar0)));
}
static Theorem build_subtract_before(void*data){
 DefinitionState*s=data;Symbol nat=require_natural(s),norm=require_to_nat(s),succ=require_successor(s),su=require_natural_successor(s),
  sum=require_integer_add(s),is=require_integer_successor(s),sub=four_color_structure_require(s,SC_SUB),
  nx=unary(nat,X),ny=unary(nat,Y),bound=set_in(Y,X),g=both(both(nx,ny),bound),z=boolean.False;
 const char*sd[]={"membership-asymmetric","membership-irreflexive","nat-successor","nat-member","nat-predecessor"};
 for(size_t i=0;i<sizeof sd/sizeof*sd;++i)(void)law(s,sd[i],false,X,Y);
 const char*ad[]={"natural-add-remainder","int-natural","to-int-identity","to-nat-identity","int-add-zero-right","int-succ-natural","int-add-succ-right","int-add-succ-left"};
 for(size_t i=0;i<sizeof ad/sizeof*ad;++i)(void)law(s,ad[i],true,X,Y);
 (void)four_color_subtract_sum(s,X,Y);
 FolOperator ops[]={{nat,0,1},{norm,0,1},{succ,0,1},{su,0,1},{sum,0,2},{is,0,1},{sub,0,2},{sets.Bigunion,0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 Theorem xnat=logic_extract(g,nx),ynat=logic_extract(g,ny),inside=logic_extract(g,bound);
 Symbol reverse=set_in(X,Y),atoms[]={bound,reverse};
 Theorem asym=guarded(law(s,"membership-asymmetric",false,Y,X),g);
 Theorem deny=boolean_tautology(term(boolean.Impl,both(unary(boolean.Not,both(bound,reverse)),bound),unary(boolean.Not,reverse)),2,atoms);
 Theorem outside=apply(deny,bool_implications_conjoin(asym,inside));
 Theorem rem=apply(law(s,"natural-add-remainder",true,X,Y),bool_implications_conjoin(bool_implications_conjoin(xnat,ynat),outside));
 Theorem witness=fol_exists_eliminate(rem),rbound=logic_and_left(witness),equation=logic_and_right(witness);
 Symbol r=view(get_thm(rbound)->y,sets.In).x;
 Theorem ns=apply(law(s,"nat-successor",false,X,Y),xnat);
 Theorem nr=apply(law(s,"nat-member",false,unary(succ,X),r),bool_implications_conjoin(ns,rbound));
 nr=fol_align_conclusion(nr,unary(nat,r));equation=fol_align_conclusion(equation,eq_value(X,term(sum,Y,r)));
 Symbol eqzero=eq_value(r,z),h=both(g,eqzero);
 Theorem collapsed=fol_object_congruence(logic_extract(h,eqzero),term(sum,ctx_lift(Y),context.Bvar0));
 collapsed=difference_chain(logic_weaken(h,equation),collapsed);
 collapsed=difference_chain(collapsed,guarded(law(s,"int-add-zero-right",true,Y,Y),h));
 Theorem yi=apply(law(s,"int-natural",true,Y,Y),logic_weaken(h,ynat));
 collapsed=difference_chain(collapsed,apply(law(s,"to-int-identity",true,Y,Y),yi));
 Theorem self=difference_rewrite(logic_weaken(h,inside),fol_object_congruence(collapsed,set_in(ctx_lift(Y),context.Bvar0)));
 Theorem impossible=logic_contradiction(fol_align_conclusion(self,set_in(Y,Y)),guarded(law(s,"membership-irreflexive",false,Y,Y),h),z);
 Theorem nz=logic_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,eqzero,z),unary(boolean.Not,eqzero),1,&eqzero));
 Theorem pred=apply(law(s,"nat-predecessor",false,r,Y),bool_implications_conjoin(nr,nz)),np=logic_and_left(pred),pe=logic_and_right(pred);
 Symbol pre=view(get_thm(np)->y,nat).x;
 Theorem rint=difference_chain(logic_eq_symmetry(pe),logic_eq_symmetry(apply(law(s,"int-succ-natural",true,pre,Y),np)));
 Theorem shifted=fol_object_congruence(rint,term(sum,ctx_lift(Y),context.Bvar0));
 shifted=difference_chain(equation,shifted);
 shifted=difference_chain(shifted,guarded(law(s,"int-add-succ-right",true,Y,pre),g));
 shifted=difference_chain(shifted,logic_eq_symmetry(guarded(law(s,"int-add-succ-left",true,Y,pre),g)));
 Theorem sk=natural_successor_view(s,Y,ynat);
 Theorem is_sk=difference_chain(apply(law(s,"int-succ-natural",true,Y,Y),ynat),logic_eq_symmetry(sk));
 shifted=difference_chain(shifted,fol_object_congruence(is_sk,term(sum,context.Bvar0,ctx_lift(pre))));
 Theorem nsk=apply(law(s,"nat-successor",false,Y,Y),ynat);
 nsk=difference_rewrite(nsk,fol_object_congruence(logic_eq_symmetry(sk),unary(nat,context.Bvar0)));
 Theorem tail=fol_object_congruence(shifted,term(sub,context.Bvar0,ctx_lift(unary(su,Y))));
 tail=difference_chain(tail,apply(four_color_subtract_sum(s,unary(su,Y),pre),bool_implications_conjoin(np,nsk)));
 Theorem current=fol_object_congruence(equation,term(sub,context.Bvar0,ctx_lift(Y)));
 current=difference_chain(current,apply(four_color_subtract_sum(s,Y,r),bool_implications_conjoin(nr,ynat)));
 Theorem rnext=difference_chain(logic_eq_symmetry(pe),logic_eq_symmetry(natural_successor_view(s,pre,np)));
 current=difference_chain(current,rnext);
 current=difference_chain(current,fol_object_congruence(logic_eq_symmetry(tail),unary(su,context.Bvar0)));
 Theorem natural=difference_rewrite(np,fol_object_congruence(logic_eq_symmetry(tail),unary(nat,context.Bvar0)));
 Theorem result=proof_equation(bool_implications_conjoin(natural,current));fol_operators_end(folds,8);return result;
}
Theorem four_color_subtract_before(DefinitionState*s,Symbol endpoint,Symbol index){
 Symbol nat=require_natural(s),su=require_natural_successor(s),sub=four_color_structure_require(s,SC_SUB),
  difference=term(sub,X,unary(su,Y)),g=both(both(unary(nat,X),unary(nat,Y)),set_in(Y,X)),
  formula=term(boolean.Impl,g,both(unary(nat,difference),eq_value(term(sub,X,Y),unary(su,difference))));
 Theorem t=lemma_require("lemma.fourcolor.arithmetic.subtract-before.v1",(ThmBody){boolean.True,formula,X,Y},build_subtract_before,s);
 return proof_equation(proof_template_instantiate(t,endpoint,index));
}

static Symbol suffix_index_formula(DefinitionState *s) {
 Symbol nat=require_natural(s),plus=require_integer_add(s),sub=four_color_structure_require(s,SC_SUB);
 Symbol i=unary(boolean.P0,X),m=unary(boolean.P1,X),r=term(sub,i,m);
 Symbol guard=both(both(unary(nat,i),unary(nat,m)),both(unary(nat,Y),unary(boolean.Not,set_in(i,m))));
 Symbol member=eq_value(set_in(i,term(plus,m,Y)),set_in(r,Y));
 return term(boolean.Impl,guard,both(unary(nat,r),member));
}

static Theorem build_suffix_index(void *data) {
 DefinitionState *s=data;
 Symbol nat=require_natural(s),plus=require_integer_add(s),sub=four_color_structure_require(s,SC_SUB);
 Symbol i=unary(boolean.P0,X),m=unary(boolean.P1,X),b=context.Bvar0;
 Theorem remainder=four_color_finitary_fact(s,"structure-subtract-remainder",X,Y);
 (void)law(s,"natural-add-membership",true,X,Y);
 FolOperator ops[]={{nat,0,1},{plus,0,2},{sub,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody formula=view(suffix_index_formula(s),boolean.Impl);
 Symbol g=formula.x,r=term(sub,i,m);
 Theorem given=logic_assume(g),positions=logic_and_left(given),rest=logic_and_right(given);
 Theorem nm=logic_and_right(positions),nw=logic_and_left(rest);
 remainder=proof_equation(proof_template_instantiate(remainder,i,m));
 Theorem chosen=apply(remainder,bool_implications_conjoin(positions,logic_and_right(rest)));
 Theorem typed=logic_and_left(chosen),representation=logic_and_right(chosen);
 Theorem shifted=apply(law(s,"natural-add-membership",true,term(boolean.Pair,r,Y),m),
   bool_implications_conjoin(bool_implications_conjoin(typed,nw),nm));
 Theorem first=fol_object_congruence(representation,set_in(b,ctx_lift(term(plus,m,Y))));
 Theorem translated=difference_chain(first,shifted);
 Theorem result=fol_align_conclusion(bool_implications_conjoin(typed,translated),formula.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(result);
}

Theorem four_color_suffix_index(DefinitionState *s,Symbol index,Symbol prefix,Symbol width) {
 (void)fol_prove_unary(require_natural(s));
 ThmBody shape={boolean.True,suffix_index_formula(s),X,Y};
 Theorem t=lemma_require("lemma.fourcolor.arithmetic.suffix-index.v1",shape,build_suffix_index,s);
 return proof_equation(proof_template_instantiate(t,term(boolean.Pair,index,prefix),width));
}
