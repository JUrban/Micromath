#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/structure.h"
#include "prover/arithmetic/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"

/* The validity flag is arbitrary. Only the two extrema are normalized.
 * This is the invariant of the actual leaf/seed fold, not pair eta. */
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol norm(DefinitionState*s,Symbol a){return unary(require_to_nat(s),a);}
static Symbol record(DefinitionState*s,Symbol a){return pair(p0(a),pair(norm(s,p0(p1(a))),norm(s,p1(p1(a)))));}
static Theorem chain(Theorem a,Theorem b){
 ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem arithmetic(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=arithmetic_challenge(name);
 Theorem t=require_arithmetic_theorem(s,c);Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));
 t=proof_equation(proof_template_instantiate(t,a,b));
 ThmBody eq=view(get_thm(t)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(t,equality_axioms.Eq,eq.x,eq.y));
}
static Symbol selection(Symbol lt,Symbol a,Symbol b,bool maximum){return ite(term(lt,a,b),maximum?b:a,maximum?a:b);}
static Theorem selection_congruence(Symbol lt,Theorem a,Theorem b,bool maximum){
 Theorem condition=proof_congruence(lt,a,b);
 return ite_rewrite(condition,maximum?b:a,maximum?a:b);
}
static Theorem selection_closed(DefinitionState*s,Symbol lt,Symbol a,Symbol b,Theorem na,Theorem nb,bool maximum){
 Symbol c=term(lt,a,b),yes=maximum?b:a,no=maximum?a:b;
 Theorem t=fol_ite_argument(require_to_nat(s),c,yes,no,yes,false);
 return chain(t,ite_rewrite(proof_refl(c),maximum?nb:na,maximum?na:nb));
}
/* One shared normalized scalar bridge. Applications do not re-prove order. */
static DefinitionState *active;
static Theorem selection_view_derive(Symbol lt,Symbol a,Symbol b,bool maximum){
 DefinitionState*s=active;
 Symbol x=norm(s,a),y=norm(s,b);
 Theorem d=opened(lt,x,y),id=arithmetic(s,"to-nat-idempotent",b,Y);
 d=chain(d,proof_congruence(sets.In,proof_refl(x),id));
 Theorem t=ite_rewrite(d,proof_refl(maximum?y:x),proof_refl(maximum?x:y));
 return chain(t,proof_symm(arithmetic_natural_extremum_selection(s,a,b,maximum)));
}
static Theorem minimum_view(Symbol lt,Symbol a,Symbol b,Symbol unused){
 (void)unused;return selection_view_derive(lt,a,b,false);
}
static Theorem maximum_view(Symbol lt,Symbol a,Symbol b,Symbol unused){
 (void)unused;return selection_view_derive(lt,a,b,true);
}
static Theorem selection_view(DefinitionState*s,Symbol lt,Symbol a,Symbol b,Theorem na,Theorem nb,bool maximum){
 active=s;
 const ProofRecipe r={.library=true,.name=maximum?"fourcolor natural maximum selector.v1":"fourcolor natural minimum selector.v1",
  .arity=2,.equation=true,.parameter=lt,.derive_for=maximum?maximum_view:minimum_view};
 Theorem t=proof_symm(selection_congruence(lt,na,nb,maximum));
 t=chain(t,proof_recipe_apply(&r,a,b,Y));
 Symbol op=maximum?require_integer_max(s):require_integer_min(s);
 return chain(t,proof_congruence(op,na,nb));
}
static Theorem selection_associative(DefinitionState*s,Symbol lt,Symbol a,Symbol b,Symbol c,bool maximum){
 Symbol x=norm(s,a),y=norm(s,b),z=norm(s,c);
 Theorem nx=arithmetic(s,"to-nat-idempotent",a,Y),ny=arithmetic(s,"to-nat-idempotent",b,Y),nz=arithmetic(s,"to-nat-idempotent",c,Y);
 Symbol xy=selection(lt,x,y,maximum),yz=selection(lt,y,z,maximum);
 Theorem nxy=selection_closed(s,lt,x,y,nx,ny,maximum),nyz=selection_closed(s,lt,y,z,ny,nz,maximum);
 Theorem vx=selection_view(s,lt,x,y,nx,ny,maximum),vy=selection_view(s,lt,y,z,ny,nz,maximum);
 Theorem left=selection_view(s,lt,xy,z,nxy,nz,maximum),right=selection_view(s,lt,x,yz,nx,nyz,maximum);
 Symbol op=maximum?require_integer_max(s):require_integer_min(s);
 left=chain(left,proof_congruence(op,vx,proof_refl(z)));
 right=chain(right,proof_congruence(op,proof_refl(x),vy));
 left=chain(left,arithmetic(s,maximum?"int-max-assoc":"int-min-assoc",pair(x,y),z));
 return chain(left,proof_symm(right));
}
bool four_color_range_law_available(const char*name){
 return !strcmp(name,"numeric-range-leaf-normalized")||!strcmp(name,"numeric-range-join-normalized")||!strcmp(name,"numeric-range-join-associative");
}
typedef struct {DefinitionState*s;const char*name;Symbol lhs,rhs;} RangeLawRequest;
static Theorem range_law_build(void*data){
 RangeLawRequest*r=data;DefinitionState*s=r->s;const char*name=r->name;Symbol lhs=r->lhs,rhs=r->rhs;
 ScratchMark mark=theory_scratch_mark();
 Symbol normal=require_to_nat(s),lt=four_color_structure_require(s,SC_LT);
 /* Prepare unary conventions before constructing or matching the views. */
 Theorem id=arithmetic(s,"to-nat-idempotent",X,Y);
 FolOperator ops[]={{normal,0,1},{lt,0,2}};FolFold folds[2];
 fol_operators_begin(folds,2,ops);
 Theorem t;
 if(!strcmp(name,"numeric-range-leaf-normalized")){
  Symbol n=norm(s,X),flag=term(equality_axioms.Eq,X,n);
  t=proof_congruence(boolean.Pair,proof_refl(flag),proof_congruence(boolean.Pair,id,id));
 }else if(!strcmp(name,"numeric-range-join-normalized")){
  Symbol a=record(s,X),b=record(s,Y),x=p0(p1(X)),y=p0(p1(Y)),u=p1(p1(X)),v=p1(p1(Y));
  Theorem nx=arithmetic(s,"to-nat-idempotent",x,Y),ny=arithmetic(s,"to-nat-idempotent",y,Y),
   nu=arithmetic(s,"to-nat-idempotent",u,Y),nv=arithmetic(s,"to-nat-idempotent",v,Y);
  Theorem low=selection_closed(s,lt,norm(s,x),norm(s,y),nx,ny,false);
  Theorem high=selection_closed(s,lt,norm(s,u),norm(s,v),nu,nv,true);
  t=proof_congruence(boolean.Pair,proof_refl(both(p0(a),p0(b))),proof_congruence(boolean.Pair,low,high));
 }else{
  theory_require(!strcmp(name,"numeric-range-join-associative"),"numeric range algebra law");
  Symbol a=p0(X),b=p1(X),c=Y;
  Theorem low=selection_associative(s,lt,p0(p1(a)),p0(p1(b)),p0(p1(c)),false);
  Theorem high=selection_associative(s,lt,p1(p1(a)),p1(p1(b)),p1(p1(c)),true);
  Theorem flags=proof_equation(proof_instantiate3(boolean.associative,p0(a),p0(b),p0(c)));
  t=proof_congruence(boolean.Pair,flags,proof_congruence(boolean.Pair,low,high));
 }
 FolFold raw[2];fol_unfold_begin(raw,four_color_numeric_range_require(s,NR_JOIN));
 fol_unfold_begin(raw+1,four_color_numeric_range_require(s,NR_LEAF));
 t=chain(fol_equal(lhs,get_thm(t)->out),t);t=chain(t,fol_equal(get_thm(t)->f,rhs));
 fol_fold_end(raw+1);fol_fold_end(raw);fol_operators_end(folds,2);
 return theory_scratch_return(mark,t);
}

/* Cache the three fixed algebra equations, regardless of whether their first
 * consumer is a standalone test, an invariant, or a concatenation proof. */
Theorem four_color_range_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();
 fol_prove_unary(require_to_nat(s));fol_prove_unary(four_color_numeric_range_require(s,NR_LEAF));
 RangeLawRequest r={s,name,0,0};const char*key;
 Symbol join=four_color_numeric_range_require(s,NR_JOIN);
 if(!strcmp(name,"numeric-range-leaf-normalized")){
  Symbol value=unary(four_color_numeric_range_require(s,NR_LEAF),X);
  r.lhs=record(s,value);r.rhs=value;key="lemma.fourcolor.numeric-range.leaf-normalized.v1";
 }else if(!strcmp(name,"numeric-range-join-normalized")){
  Symbol value=term(join,record(s,X),record(s,Y));
  r.lhs=record(s,value);r.rhs=value;key="lemma.fourcolor.numeric-range.join-normalized.v1";
 }else{
  theory_require(!strcmp(name,"numeric-range-join-associative"),"numeric range algebra name");
  Symbol a=record(s,p0(X)),b=record(s,p1(X)),c=record(s,Y);
  r.lhs=term(join,term(join,a,b),c);r.rhs=term(join,a,term(join,b,c));
  key="lemma.fourcolor.numeric-range.join-associative.v1";
 }
 Theorem t=lemma_require(key,(ThmBody){r.lhs,r.rhs,X,Y},range_law_build,&r);
 t=chain(fol_equal(lhs,r.lhs),t);t=chain(t,fol_equal(r.rhs,rhs));
 return theory_scratch_return(mark,t);
}

/* Every reachable range accumulator has normalized extrema. The validity flag
 * is deliberately unconstrained; malformed entries may make it false. */
static Theorem range_truth(DefinitionState*s,const char*name,bool arith,Symbol a,Symbol b){
 const DefinitionChallenge*c=arith?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arith?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 t=chain(proof_equation(t),opened(definition_require(s,&c->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem range_under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem range_apply(Theorem rule,Theorem fact){
 ThmBody r=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,r.x));
}
static Theorem range_eq_chain(DefinitionState*s,Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x){
  /* Native substitution may expose record projections; compare that small
   * algebra while keeping the recurrence opaque. */
  FolFold raw[2];fol_unfold_begin(raw,four_color_numeric_range_require(s,NR_JOIN));
  fol_unfold_begin(raw+1,four_color_numeric_range_require(s,NR_LEAF));
  Theorem equal=fol_equal(x.y,y.x);fol_fold_end(raw+1);fol_fold_end(raw);
  a=logic_eq_transitive(a,range_under(get_thm(a)->x,equal));
 }
 return logic_eq_transitive(a,b);
}
static ThmBody range_run(DefinitionState*s,Symbol word){
 Theorem t=opened(four_color_numeric_range_require(s,NR_RANGE),word,word);
 ThmBody choice=view(get_thm(t)->f,conditional.Ite),branches=view(choice.y,boolean.Pair);
 return view(branches.y,require_natural_recursion(s));
}
typedef struct {DefinitionState*s;Symbol rec,join,leaf,nat,succ;Theorem closed,leaf_closed;} RangePrefix;
static RangePrefix *range_prefix_active;
/* Congruence for two normalizing inputs, with no assumption about a record's
 * shape beyond the supplied equalities. */
static Theorem range_join_inputs(DefinitionState*s,Symbol a,Symbol b,Theorem na,Theorem nb){
 Symbol j=four_color_numeric_range_require(s,NR_JOIN);
 Theorem t=fol_object_congruence(na,term(j,context.Bvar0,ctx_lift(record(s,b))));
 return range_eq_chain(s,t,fol_object_congruence(nb,term(j,ctx_lift(a),context.Bvar0)));
}
static Theorem range_prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 RangePrefix*p=range_prefix_active;DefinitionState*s=p->s;Symbol g=get_thm(number)->x;
 ThmBody run=range_run(s,X),args=view(run.x,boolean.Pair);
 Theorem step=range_apply(range_truth(s,"nat-recursion-successor",false,pair(args.x,n),run.y),number);
 ThmBody eq=view(get_thm(step)->y,equality_axioms.Eq),call=view(eq.y,context.Let);
 step=range_eq_chain(s,step,range_under(g,fol_value(call.x,call.y)));
 ThmBody join=view(view(get_thm(step)->y,equality_axioms.Eq).y,p->join),leaf=view(join.y,p->leaf);
 Theorem nc=range_under(g,proof_equation(proof_template_instantiate(p->leaf_closed,leaf.x,Y)));
 hypothesis=fol_align_conclusion(hypothesis,eq_value(record(s,join.x),join.x));
 Theorem inputs=range_join_inputs(s,join.x,join.y,hypothesis,nc);
 Theorem out=fol_object_congruence(logic_eq_symmetry(inputs),record(s,context.Bvar0));
 Theorem closed=proof_equation(proof_template_instantiate(p->closed,join.x,join.y));
 out=range_eq_chain(s,out,range_under(g,closed));out=range_eq_chain(s,out,inputs);
 out=range_eq_chain(s,fol_object_congruence(step,record(s,context.Bvar0)),out);
 return range_eq_chain(s,out,logic_eq_symmetry(step));
}
static Theorem range_prefix_build(void*data){
 DefinitionState*s=data;RangePrefix p={.s=s,.rec=require_natural_recursion(s),.join=four_color_numeric_range_require(s,NR_JOIN),
  .leaf=four_color_numeric_range_require(s,NR_LEAF),.nat=require_natural(s),.succ=require_successor(s)};
 Symbol leaf=unary(p.leaf,X),j=term(p.join,record(s,X),record(s,Y));
 p.closed=four_color_range_law(s,"numeric-range-join-normalized",record(s,j),j);
 p.leaf_closed=four_color_range_law(s,"numeric-range-leaf-normalized",record(s,leaf),leaf);
 (void)range_truth(s,"nat-recursion-zero",false,X,Y);(void)range_truth(s,"nat-recursion-successor",false,X,Y);
 (void)range_truth(s,"nat-weak-induction",false,X,Y);
 FolOperator ops[]={{p.rec,2,2},{p.join,0,2},{p.leaf,0,1},{p.nat,0,1},{p.succ,0,1},
  {require_to_nat(s),0,1},{four_color_structure_require(s,SC_AT),0,2},{require_natural_successor(s),0,1}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);
 ThmBody run=range_run(s,X),args=view(run.x,boolean.Pair),seed=view(args.x,p.leaf);
 Theorem zero=range_truth(s,"nat-recursion-zero",false,args.x,run.y);
 ThmBody e=view(get_thm(zero)->f,equality_axioms.Eq);
 zero=eq_eliminate(proof_as_application(zero,equality_axioms.Eq,e.x,e.y));
 Theorem base=proof_equation(proof_template_instantiate(p.leaf_closed,seed.x,Y));
 // N(R(seed,0)) = R(seed,0).
 Symbol normal_body=record(s,context.Bvar0);
 Theorem t=fol_object_congruence(range_under(boolean.True,zero),normal_body);
 t=range_eq_chain(s,t,range_under(boolean.True,base));t=range_eq_chain(s,t,range_under(boolean.True,proof_symm(zero)));
 Symbol b=context.Bvar0,step=ctx_comp(run.y,ctx_keep(context.Tail)),r=term(p.rec,pair(ctx_lift(args.x),b),step),
  predicate=eq_value(record(s,r),r);
 RangePrefix*saved=range_prefix_active;range_prefix_active=&p;
 Theorem all=arithmetic_natural_induction(s,predicate,logic_close(t),range_prefix_step,require_to_nat(s));range_prefix_active=saved;
 Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),Y);
 result=proof_equation(logic_close(result));
 Symbol run_y=term(p.rec,pair(args.x,Y),run.y),formula=term(boolean.Impl,unary(p.nat,Y),eq_value(record(s,run_y),run_y));
 FolFold raw[2];fol_unfold_begin(raw,p.join);fol_unfold_begin(raw+1,p.leaf);
 result=chain(result,fol_equal(get_thm(result)->f,formula));fol_fold_end(raw+1);fol_fold_end(raw);
 fol_operators_end(folds,8);return proof_equation(result);
}
Theorem four_color_range_prefix_normalized(DefinitionState*s,Symbol word,Symbol n,Theorem number){
 ScratchMark mark=theory_scratch_mark();Symbol nat=require_natural(s);fol_prove_unary(nat);
 ThmBody run=range_run(s,X),args=view(run.x,boolean.Pair);
 Symbol r=term(run.f,pair(args.x,Y),run.y),formula=term(boolean.Impl,unary(nat,Y),eq_value(record(s,r),r));
 Theorem t=lemma_require("lemma.fourcolor.range.prefix-normalized.v1",(ThmBody){boolean.True,formula,X,Y},range_prefix_build,s);
 t=proof_equation(proof_template_instantiate(t,word,n));
 return theory_scratch_return(mark,range_apply(t,number));
}
Theorem four_color_range_associative_at(DefinitionState*s,Symbol a,Symbol b,Symbol c,Theorem na,Theorem nb,Theorem nc){
 ScratchMark mark=theory_scratch_mark();Symbol j=four_color_numeric_range_require(s,NR_JOIN),g=get_thm(na)->x;
 Symbol x=record(s,p0(X)),y=record(s,p1(X)),z=record(s,Y);
 Theorem schema=four_color_range_law(s,"numeric-range-join-associative",term(j,term(j,x,y),z),term(j,x,term(j,y,z)));
 schema=proof_equation(proof_template_instantiate(schema,pair(a,b),c));
 Theorem ab=range_join_inputs(s,a,b,na,nb),bc=range_join_inputs(s,b,c,nb,nc);
 Theorem left=fol_object_congruence(ab,term(j,context.Bvar0,ctx_lift(record(s,c))));
 left=range_eq_chain(s,left,fol_object_congruence(nc,term(j,ctx_lift(term(j,a,b)),context.Bvar0)));
 Theorem right=fol_object_congruence(na,term(j,context.Bvar0,ctx_lift(term(j,record(s,b),record(s,c)))));
 right=range_eq_chain(s,right,fol_object_congruence(bc,term(j,ctx_lift(a),context.Bvar0)));
 Theorem out=range_eq_chain(s,logic_eq_symmetry(left),range_under(g,schema));
 out=range_eq_chain(s,out,right);return theory_scratch_return(mark,out);
}
