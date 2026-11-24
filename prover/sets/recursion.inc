#include "prover/logic/ite-rewrite.h"
/* Local recursive graphs are compared before they are assembled. Each lemma
 * below is proved from membership induction, with no global universe of graphs. */
/* Both engines have the same local graph construction. Only the strict
 * predecessor set and its proved induction rule differ. The theorem builder
 * saves/restores this mode across nested prerequisite requests. */
/* Named graph laws can already be loaded with folded function/domain views.
 * Match the actual consumer endpoint after its lazy preparation, rather than
 * depending on which library happened to initialize those views first. */
static Theorem rec_compose(Theorem premise,Theorem law){
  return bool_implication_transitive(match(premise,get_thm(law)->x),law);
}
static bool rec_descendants;
static Symbol rec_predecessors(Symbol x){return rec_descendants?closure(x):x;}
static Theorem rec_recipe(const ProofRecipe *recipe,const Symbol *args){
  ProofRecipe selected=*recipe;
  if(rec_descendants){
    /* The in-memory matcher compares callback/parameter, while persistent
     * keys for derive_many use the name. Distinguish BOTH identities. Names
     * outlive cached descriptors; the finite set is bounded by this module. */
    static struct {const ProofRecipe *recipe;char name[160];} names[32];
    static size_t count;
    size_t i=0;while(i<count&&names[i].recipe!=recipe)++i;
    if(i==count){
      theory_require(count<sizeof(names)/sizeof(*names),"descendant recipe names");
      int n=snprintf(names[i].name,sizeof(names[i].name),"descendant/%s",recipe->name);
      theory_require(n>0&&(size_t)n<sizeof(names[i].name),"descendant recipe identifier");
      names[i].recipe=recipe;++count;
    }
    selected.name=names[i].name;
    selected.parameter=require_transitive_closure(active_definitions);
  }
  return proof_recipe_apply_many(&selected,args);
}
static Theorem rec_property(const char *name,Symbol a,Symbol b){
  if(!rec_descendants)return property(name,a,b);
  char key[96];int n=snprintf(key,sizeof(key),"tc-%s",name);
  theory_require(n>0&&(size_t)n<sizeof(key),"descendant recursion theorem name");
  return property(key,a,b);
}
static Theorem rec_induct(Symbol g,Symbol predicate,InductionStep prove,void *data){
  return induct_by(rec_descendants?"tc-induction":"membership-induction",g,predicate,prove,data);
}
static Symbol rec_rebase(Symbol f) { return ctx_comp(f,ctx_keep(context.Tail)); }
static Symbol rec_pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol rec_solution(Symbol g,Symbol f) {
  Symbol x=context.Bvar0,lg=ctx_lift(g);
  Symbol step=eq_value(fun_apply(lg,x),ctx_let(rec_pair(x,fun_restrict(lg,rec_predecessors(x))),rec_rebase(f)));
  return and(fun_function(g),and(transitive(fun_domain(g)),all_in(fun_domain(g),step)));
}
static Symbol rec_law(Symbol g,Symbol f,Symbol x) {
  return eq_value(fun_apply(g,x),ctx_let(rec_pair(x,fun_restrict(g,rec_predecessors(x))),f));
}
/* Prove binder elimination on small parameters, then substitute the actual
 * graphs. Expanding their choice witnesses at each use repeats large context
 * proofs. The schemas below are ordinary checked theorems and persist with
 * the shared recipes in a saved theory. */
static Theorem rec_at_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],f=v[1],x=v[2],guard=and(rec_solution(g,f),set_in(x,fun_domain(g)));
  Theorem solution=logic_and_left(logic_assume(guard));
  Theorem result=fol_all_eliminate(logic_and_right(logic_and_right(solution)),x);
  result=match(result,term(boolean.Impl,set_in(x,fun_domain(g)),rec_law(g,f,x)));
  result=logic_apply(result,logic_extract(guard,set_in(x,fun_domain(g))));
  return theory_scratch_return(mark,result);
}
static Theorem rec_at(Theorem solution,Symbol g,Symbol f,Symbol x,Theorem domain) {
  static const ProofRecipe r={.name="recursive solution equation at a point.v1",.arity=3,.derive_many=rec_at_derive};
  const Symbol args[]={g,f,x};
  Theorem law=rec_recipe(&r,args);
  return rec_compose(bool_implications_conjoin(solution,domain),law);
}
static Theorem rec_domain_below(Symbol g,Symbol x,Theorem solution,Theorem member) {
  Theorem trans=logic_and_left(logic_and_right(solution));
  Theorem sub=transitive_subset(fun_domain(g),x,trans,member);
  if(!rec_descendants)return sub;
  return apply_match(tc_fact(get_thm(member)->x,"tc-least",x,fun_domain(g)),bool_implications_conjoin(sub,trans));
}
typedef struct { Symbol g,h,f; } RecAgreement;
static Symbol rec_agreement_predicate(Symbol g,Symbol h) {
  Symbol x=context.Bvar0;
  return term(boolean.Impl,and(set_in(x,ctx_lift(fun_domain(g))),set_in(x,ctx_lift(fun_domain(h)))),
    eq_value(fun_apply(ctx_lift(g),x),fun_apply(ctx_lift(h),x)));
}
static Theorem rec_agreement_step(Symbol local,Symbol x,Theorem smaller,void *data) {
  RecAgreement *d=data; Symbol g=d->g,h=d->h,f=d->f;
  Symbol pred=rec_predecessors(x);
  Symbol domains=and(set_in(x,fun_domain(g)),set_in(x,fun_domain(h)));
  Symbol guard=and(local,domains);
  Theorem sg=logic_extract(guard,rec_solution(g,f)),sh=logic_extract(guard,rec_solution(h,f));
  Theorem gx=logic_extract(guard,set_in(x,fun_domain(g))),hx=logic_extract(guard,set_in(x,fun_domain(h)));
  Theorem gb=rec_domain_below(g,x,sg,gx),hb=rec_domain_below(h,x,sh,hx);
  Symbol agreement=all_in(pred,eq_value(fun_apply(ctx_lift(g),context.Bvar0),fun_apply(ctx_lift(h),context.Bvar0)));
  Symbol y=fol_witness(agreement,false),inner=and(guard,set_in(y,pred));
  Theorem gy=logic_apply(rec_compose(logic_weaken(inner,gb),set_subset_eliminate(y,pred,fun_domain(g))),logic_extract(inner,set_in(y,pred)));
  Theorem hy=logic_apply(rec_compose(logic_weaken(inner,hb),set_subset_eliminate(y,pred,fun_domain(h))),logic_extract(inner,set_in(y,pred)));
  Theorem ih=fol_all_eliminate(logic_weaken(inner,smaller),y);
  ih=apply_match(ih,logic_extract(inner,set_in(y,pred)));
  ih=apply_match(ih,bool_implications_conjoin(gy,hy));
  ih=match(ih,eq_value(fun_apply(g,y),fun_apply(h,y)));
  Theorem every=fol_all_intro(agreement,logic_curry(ih));
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(logic_and_left(sg),logic_and_left(sh)),
    bool_implications_conjoin(bool_implications_conjoin(gb,hb),every));
  Theorem same=rec_compose(premise,fun_restrict_equal(g,h,pred));
  ConditionalEquation args=conditional_argument(boolean.Pair,conditional_equation(same),x,true);
  ConditionalEquation value=conditional_let(args,f);
  value=conditional_transitive(conditional_equation(rec_at(sg,g,f,x,gx)),value);
  value=conditional_transitive(value,conditional_symmetry(conditional_equation(rec_at(sh,h,f,x,hx))));
  return logic_curry(conditional_predicate(value));
}
static Theorem recursion_agreement(void) {
  RecAgreement d={boolean.P0,boolean.P1,Y};
  Symbol guard=and(rec_solution(d.g,d.f),rec_solution(d.h,d.f));
  proof_profile_enter("recursive graphs agree: membership induction");
  Theorem result=rec_induct(guard,rec_agreement_predicate(d.g,d.h),rec_agreement_step,&d);
  proof_profile_leave();
  return match(result,quant_all_implies(
    and(set_in(context.Bvar0,ctx_lift(fun_domain(d.g))),set_in(context.Bvar0,ctx_lift(fun_domain(d.h)))),
    eq_value(fun_apply(ctx_lift(d.g),context.Bvar0),fun_apply(ctx_lift(d.h),context.Bvar0))));
}
static Symbol rec_family(Symbol k,Symbol f) { return all_in(k,rec_solution(context.Bvar0,rec_rebase(f))); }
static Theorem rec_family_at_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol k=v[0],f=v[1],g=v[2],guard=and(rec_family(k,f),set_in(g,k));
  Theorem at=fol_all_eliminate(logic_and_left(logic_assume(guard)),g);
  at=apply_match(at,logic_and_right(logic_assume(guard)));
  return theory_scratch_return(mark,match(at,rec_solution(g,f)));
}
static Theorem rec_family_at(Theorem family,Symbol f,Symbol g,Theorem member) {
  static const ProofRecipe r={.name="recursive family member.v1",.arity=3,.derive_many=rec_family_at_derive};
  Symbol k=app(get_thm(member)->y,sets.In).y;
  const Symbol args[]={k,f,g};
  Theorem law=rec_recipe(&r,args);
  return rec_compose(bool_implications_conjoin(family,member),law);
}
static Theorem rec_agree_at_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],h=v[1],f=v[2],x=v[3];
  Symbol solutions=and(rec_solution(g,f),rec_solution(h,f));
  Symbol domains=and(set_in(x,fun_domain(g)),set_in(x,fun_domain(h)));
  Symbol guard=and(solutions,domains);
  Theorem law=logic_from_truth(guard,rec_property("recursion-agreement",rec_pair(g,h),f));
  law=apply_match(law,logic_extract(guard,solutions));
  law=fol_all_eliminate(law,x);
  law=match(apply_match(law,logic_extract(guard,domains)),eq_value(fun_apply(g,x),fun_apply(h,x)));
  return theory_scratch_return(mark,law);
}
static Theorem rec_agree_at(Symbol g,Symbol h,Symbol f,Symbol x,Theorem sg,Theorem sh,Theorem gx,Theorem hx) {
  static const ProofRecipe r={.name="recursive solutions agree at a point.v1",.arity=4,.derive_many=rec_agree_at_derive};
  const Symbol args[]={g,h,f,x};
  Theorem law=rec_recipe(&r,args);
  Theorem premise=bool_implications_conjoin(bool_implications_conjoin(sg,sh),bool_implications_conjoin(gx,hx));
  return rec_compose(premise,law);
}
static Theorem rec_union_member(Symbol k,Symbol g,Symbol e,Theorem outer,Theorem inner) {
  Theorem equation=union_membership(e,k);
  Theorem result=fol_exists_intro(get_thm(equation)->f,g,bool_implications_conjoin(outer,inner));
  return logic_rewrite_reverse(result,equation);
}
static Theorem rec_union_subset(Symbol k,Symbol g,Theorem member) {
  Symbol guard=get_thm(member)->x,u=set_bigunion(k),e=set_subset_witness(g,u),local=and(guard,set_in(e,g));
  Theorem result=rec_union_member(k,g,e,logic_weaken(local,member),logic_extract(local,set_in(e,g)));
  return set_subset_intro(g,u,logic_curry(result));
}
static Theorem rec_union_origin(Symbol k,Symbol e,Theorem member,Symbol *g) {
  Theorem result=logic_rewrite(member,union_membership(e,k));
  *g=fol_witness(get_thm(result)->y,true);
  return fol_exists_eliminate(result);
}
static Theorem rec_union_domain_origin(Symbol k,Symbol x,Theorem member,Symbol *g) {
  Symbol e;
  Theorem projected=fun_projection_witness(set_bigunion(k),x,false,member,&e);
  Theorem parts=rec_union_origin(k,e,logic_and_left(projected),g);
  Theorem domain=fun_projection_intro(*g,x,e,false,logic_and_right(parts),logic_and_right(projected));
  return bool_implications_conjoin(logic_and_left(parts),domain);
}
static Theorem rec_edge_value(Symbol g,Symbol e,Theorem function,Theorem member) {
  Theorem result=rec_compose(bool_implications_conjoin(function,member),fun_edge_description(g,e));
  result=logic_eq_argument(boolean.P1,result,e,false);
  return match(result,eq_value(unary(boolean.P1,e),fun_apply(g,unary(boolean.P0,e))));
}
static Theorem rec_union_function(Symbol k,Symbol f,Theorem family) {
  Symbol guard=get_thm(family)->x,u=set_bigunion(k),relation=fun_relation(u),e=fol_witness(relation,false),g;
  Symbol local=and(guard,set_in(e,u));
  Theorem origin=rec_union_origin(k,e,logic_extract(local,set_in(e,u)),&g);
  Theorem solution=rec_family_at(logic_weaken(local,family),f,g,logic_and_left(origin));
  Theorem shaped=logic_apply(fol_all_eliminate(logic_and_left(logic_and_left(solution)),e),logic_and_right(origin));
  Theorem rel=fol_all_intro(relation,logic_curry(shaped));
  /* The unique-value half of function uses one paired universal binder. */
  ThmBody fn=app(fun_function(u),boolean.And);
  Symbol unique=fn.y,w=fol_witness(unique,false),a=unary(boolean.P0,w),b=unary(boolean.P1,w);
  Symbol x=unary(boolean.P0,a),z=unary(boolean.P0,b),key=eq_value(x,z),h;
  Symbol members=and(set_in(a,u),set_in(b,u)); local=and(and(guard,members),key);
  Theorem ga=rec_union_origin(k,a,logic_extract(local,set_in(a,u)),&g);
  Theorem hb=rec_union_origin(k,b,logic_extract(local,set_in(b,u)),&h);
  Theorem sg=rec_family_at(logic_weaken(local,family),f,g,logic_and_left(ga));
  Theorem sh=rec_family_at(logic_weaken(local,family),f,h,logic_and_left(hb));
  Theorem gx=fun_projection_member(g,a,false,logic_and_right(ga)),hz=fun_projection_member(h,b,false,logic_and_right(hb));
  Theorem hx=logic_eq_rewrite(hz,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(local,key)),fun_domain(h),false));
  Theorem agree=rec_agree_at(g,h,f,x,sg,sh,gx,hx);
  Theorem changed=fol_object_congruence(logic_extract(local,key),fun_apply(ctx_lift(h),context.Bvar0));
  changed=match(changed,eq_value(fun_apply(h,x),fun_apply(h,z)));
  Theorem av=rec_edge_value(g,a,logic_and_left(sg),logic_and_right(ga));
  Theorem bv=rec_edge_value(h,b,logic_and_left(sh),logic_and_right(hb));
  Theorem equal=logic_eq_transitive(logic_eq_transitive(logic_eq_transitive(av,agree),changed),logic_eq_symmetry(bv));
  Theorem uniq=fol_all_intro(unique,logic_curry(logic_curry(equal)));
  return bool_implications_conjoin(rel,uniq);
}
/* A functional extension preserves an old recursion equation whenever the
 * predecessors of its argument are already in the old domain. */
static Theorem rec_extension_at(Symbol g,Symbol h,Symbol f,Symbol x,Theorem sg,Theorem hf,Theorem inclusion,Theorem domain,Theorem below) {
  Theorem restriction=rec_compose(bool_implications_conjoin(hf,bool_implications_conjoin(inclusion,below)),fun_restrict_subgraph(g,h,rec_predecessors(x)));
  Theorem value=rec_compose(bool_implications_conjoin(hf,bool_implications_conjoin(inclusion,domain)),fun_subset_value(g,h,x));
  ConditionalEquation same=conditional_argument(boolean.Pair,conditional_equation(restriction),x,true);
  same=conditional_let(same,f);
  ConditionalEquation result=conditional_transitive(conditional_symmetry(conditional_equation(value)),conditional_equation(rec_at(sg,g,f,x,domain)));
  result=conditional_transitive(result,same);
  return conditional_predicate(result);
}
static Theorem rec_union_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol k=v[0],f=v[1],u=set_bigunion(k),guard=rec_family(k,f);
  Theorem family=logic_assume(guard),function=rec_union_function(k,f,family);
  Symbol dom=fun_domain(u),w=set_subset_witness(set_bigunion(dom),dom),local=and(guard,set_in(w,set_bigunion(dom)));
  Theorem pair=logic_rewrite(logic_extract(local,set_in(w,set_bigunion(dom))),union_membership(w,dom));
  Symbol x=fol_witness(get_thm(pair)->y,true),g;
  pair=fol_exists_eliminate(pair);
  Theorem origin=rec_union_domain_origin(k,x,logic_and_left(pair),&g);
  Theorem sg=rec_family_at(logic_weaken(local,family),f,g,logic_and_left(origin));
  Theorem inside=transitive_member(fun_domain(g),x,w,logic_and_left(logic_and_right(sg)),logic_and_right(origin),logic_and_right(pair));
  Theorem inclusion=rec_union_subset(k,g,logic_and_left(origin));
  Theorem domains=rec_compose(inclusion,fun_subset_domain(g,u));
  inside=logic_apply(rec_compose(domains,set_subset_eliminate(w,fun_domain(g),dom)),inside);
  Theorem trans=set_subset_intro(set_bigunion(dom),dom,logic_curry(inside));
  Symbol formula=app(app(rec_solution(u,f),boolean.And).y,boolean.And).y;
  x=fol_witness(formula,false); local=and(guard,set_in(x,dom));
  origin=rec_union_domain_origin(k,x,logic_extract(local,set_in(x,dom)),&g);
  sg=rec_family_at(logic_weaken(local,family),f,g,logic_and_left(origin));
  inclusion=rec_union_subset(k,g,logic_and_left(origin));
  Theorem domain=logic_and_right(origin),below=rec_domain_below(g,x,sg,domain);
  Theorem law=rec_extension_at(g,u,f,x,sg,logic_weaken(local,function),inclusion,domain,below);
  law=fol_all_intro(formula,logic_curry(law));
  return theory_scratch_return(mark,bool_implications_conjoin(function,bool_implications_conjoin(trans,law)));
}
static Theorem rec_union(Symbol k,Symbol f) {
  static const ProofRecipe r={.name="union of recursive solutions.v1",.arity=2,.derive_many=rec_union_derive};
  const Symbol args[]={k,f}; return rec_recipe(&r,args);
}
static Theorem recursion_union(void) { return rec_union(X,Y); }
static Theorem rec_insert_edge(Symbol g,Symbol x,Symbol value,Symbol guard) {
  Symbol edge=rec_pair(x,value);
  Theorem same=logic_from_truth(guard,proof_equation(eq_reflexive(edge)));
  return logic_rewrite_reverse(logic_or_intro(same,set_in(edge,g),true),fun_insert_membership(g,x,value,edge));
}
static Theorem rec_extend_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],f=v[1],x=v[2],dom=fun_domain(g),guard=and(rec_solution(g,f),set_subset(rec_predecessors(x),dom));
  Symbol value=ctx_let(rec_pair(x,fun_restrict(g,rec_predecessors(x))),f),h=fun_insert(g,x,value),hd=fun_domain(h);
  Theorem sg=logic_extract(guard,rec_solution(g,f)),below=logic_extract(guard,set_subset(rec_predecessors(x),dom));
  Symbol local=and(guard,set_in(x,dom));
  Theorem compatible=logic_curry(rec_at(logic_weaken(local,sg),g,f,x,logic_extract(local,set_in(x,dom))));
  Theorem hf=rec_compose(bool_implications_conjoin(logic_and_left(sg),compatible),fun_insert_function(g,x,value));
  Theorem inclusion=logic_from_truth(guard,fun_insert_subset(g,x,value));
  Theorem domains=rec_compose(inclusion,fun_subset_domain(g,h));
  /* The new domain is transitive: every predecessor of x was already present. */
  Symbol w=set_subset_witness(set_bigunion(hd),hd); local=and(guard,set_in(w,set_bigunion(hd)));
  Theorem member=logic_rewrite(logic_extract(local,set_in(w,set_bigunion(hd))),union_membership(w,hd));
  Symbol z=fol_witness(get_thm(member)->y,true); member=fol_exists_eliminate(member);
  Theorem cases=logic_rewrite(logic_and_left(member),fun_insert_domain(g,x,value,z));
  Symbol old=and(local,set_in(z,dom)),fresh=and(local,eq_value(z,x));
  Theorem a=transitive_member(dom,z,w,logic_weaken(old,logic_and_left(logic_and_right(sg))),logic_extract(old,set_in(z,dom)),logic_weaken(old,logic_and_right(member)));
  Theorem b=logic_eq_rewrite(logic_weaken(fresh,logic_and_right(member)),logic_eq_argument(sets.In,logic_extract(fresh,eq_value(z,x)),w,true));
  if(rec_descendants)b=tc_subset_at(tc_fact(fresh,"tc-contains",x,Y),b,w,x,closure(x));
  b=logic_apply(rec_compose(logic_weaken(fresh,below),set_subset_eliminate(w,rec_predecessors(x),dom)),b);
  member=logic_or_cases(cases,a,b);
  member=logic_apply(rec_compose(logic_weaken(local,domains),set_subset_eliminate(w,dom,hd)),member);
  Theorem trans=set_subset_intro(set_bigunion(hd),hd,logic_curry(member));
  /* At x, the inserted edge has the stipulated value. */
  Theorem new_edge=rec_insert_edge(g,x,value,guard);
  Theorem new_value=rec_compose(bool_implications_conjoin(hf,new_edge),fun_apply_value(h,x,value));
  Theorem restriction=rec_compose(bool_implications_conjoin(hf,bool_implications_conjoin(inclusion,below)),fun_restrict_subgraph(g,h,rec_predecessors(x)));
  ConditionalEquation rhs=conditional_let(conditional_argument(boolean.Pair,conditional_equation(restriction),x,true),f);
  Theorem at_x=conditional_predicate(conditional_transitive(conditional_equation(new_value),rhs));
  Symbol formula=app(app(rec_solution(h,f),boolean.And).y,boolean.And).y;
  z=fol_witness(formula,false); local=and(guard,set_in(z,hd));
  cases=logic_rewrite(logic_extract(local,set_in(z,hd)),fun_insert_domain(g,x,value,z));
  old=and(local,set_in(z,dom)); fresh=and(local,eq_value(z,x));
  Theorem old_sg=logic_weaken(old,sg),in_dom=logic_extract(old,set_in(z,dom));
  a=rec_extension_at(g,h,f,z,old_sg,logic_weaken(old,hf),logic_weaken(old,inclusion),in_dom,rec_domain_below(g,z,old_sg,in_dom));
  Symbol body=rec_law(ctx_lift(h),rec_rebase(f),context.Bvar0);
  Theorem change=fol_predicate_congruence(logic_extract(fresh,eq_value(z,x)),body);
  change=match(change,eq_value(rec_law(h,f,z),rec_law(h,f,x)));
  b=logic_eq_rewrite(logic_weaken(fresh,at_x),logic_eq_symmetry(change));
  Theorem all=fol_all_intro(formula,logic_curry(logic_or_cases(cases,a,b)));
  return theory_scratch_return(mark,bool_implications_conjoin(hf,bool_implications_conjoin(trans,all)));
}
static Theorem rec_extend(Symbol g,Symbol f,Symbol x) {
  static const ProofRecipe r={.name="extend a recursive solution.v1",.arity=3,.derive_many=rec_extend_derive};
  const Symbol args[]={g,f,x}; return rec_recipe(&r,args);
}
static Theorem recursion_extension(void) { return rec_extend(boolean.P0,Y,boolean.P1); }
static Symbol rec_exists_body(Symbol x,Symbol f) {
  return and(rec_solution(context.Bvar0,rec_rebase(f)),set_in(ctx_lift(x),fun_domain(context.Bvar0)));
}
static Symbol rec_exists(Symbol x,Symbol f) { return quant_exists(rec_exists_body(x,f)); }
static Symbol rec_witness(Symbol x,Symbol f) { return quant_choice(rec_exists_body(x,f)); }
/* Existence supplies one chosen local solution; the induction and the final
 * restriction construction share its evaluated properties. */
static Theorem rec_witness_properties_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol x=v[0],f=v[1];
  Theorem result=fol_exists_eliminate(logic_assume(rec_exists(x,f)));
  return theory_scratch_return(mark,match(result,
    and(rec_solution(rec_witness(x,f),f),set_in(x,fun_domain(rec_witness(x,f))))));
}
static Theorem rec_witness_properties(Symbol x,Symbol f) {
  static const ProofRecipe r={.name="chosen predecessor solution properties.v1",.arity=3,.derive_many=rec_witness_properties_derive};
  const Symbol args[]={x,f,Y}; return rec_recipe(&r,args);
}
static Theorem rec_predecessor_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0],f=v[1],x=v[2];
  Symbol smaller=all_in(a,rec_exists(context.Bvar0,rec_rebase(f))),guard=and(smaller,set_in(x,a));
  Theorem result=apply_match(fol_all_eliminate(logic_and_left(logic_assume(guard)),x),logic_and_right(logic_assume(guard)));
  result=match(result,rec_exists(x,f));
  return theory_scratch_return(mark,rec_compose(result,rec_witness_properties(x,f)));
}
static Theorem rec_predecessor(Theorem smaller,Symbol x,Symbol f,Theorem member) {
  static const ProofRecipe r={.name="recursive predecessor witness.v1",.arity=3,.derive_many=rec_predecessor_derive};
  Symbol a=app(get_thm(member)->y,sets.In).y;
  const Symbol args[]={a,f,x};
  Theorem law=rec_recipe(&r,args);
  smaller=match(smaller,all_in(a,rec_exists(context.Bvar0,rec_rebase(f))));
  return rec_compose(bool_implications_conjoin(smaller,member),law);
}
/* Introduce the existential before substituting a large assembled graph. */
static Theorem rec_exists_intro_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol x=v[0],f=v[1],g=v[2],guard=and(rec_solution(g,f),set_in(x,fun_domain(g)));
  return theory_scratch_return(mark,fol_exists_intro(rec_exists(x,f),g,logic_assume(guard)));
}
static Theorem rec_exists_intro(Symbol x,Symbol f,Symbol g,Theorem properties) {
  static const ProofRecipe r={.name="recursive solution existence witness.v1",.arity=3,.derive_many=rec_exists_intro_derive};
  const Symbol args[]={x,f,g};
  return rec_compose(properties,rec_recipe(&r,args));
}
static Theorem rec_existence_step(Symbol guard,Symbol x,Theorem smaller,void *data) {
  Symbol pred=rec_predecessors(x),f=*(Symbol *)data,pick=rec_witness(context.Bvar0,rec_rebase(f)),k=set_image(pred,pick),u=set_bigunion(k);
  Symbol family=rec_family(k,f),g=fol_witness(family,false),local=and(guard,set_in(g,k));
  Theorem image=logic_rewrite(logic_extract(local,set_in(g,k)),set_image_membership(g,pred,pick));
  Symbol y=fol_witness(get_thm(image)->y,true); image=fol_exists_eliminate(image);
  image=match(image,and(set_in(y,pred),eq_value(g,rec_witness(y,f))));
  Theorem selected=rec_predecessor(logic_weaken(local,smaller),y,f,logic_and_left(image));
  Theorem rewrite=fol_predicate_congruence(logic_and_right(image),rec_solution(context.Bvar0,rec_rebase(f)));
  rewrite=match(rewrite,eq_value(rec_solution(g,f),rec_solution(rec_witness(y,f),f)));
  Theorem at=logic_eq_rewrite(logic_and_left(selected),logic_eq_symmetry(rewrite));
  Theorem every=fol_all_intro(family,logic_curry(at));
  Theorem solution=rec_compose(every,rec_union(k,f));
  /* The chosen predecessor solutions together cover every member of x. */
  y=set_subset_witness(pred,fun_domain(u)); local=and(guard,set_in(y,pred));
  selected=rec_predecessor(logic_weaken(local,smaller),y,f,logic_extract(local,set_in(y,pred)));
  Symbol chosen=rec_witness(y,f);
  Theorem member_law=set_image_membership(chosen,pred,pick);
  Theorem reflexive=logic_from_truth(local,proof_equation(eq_reflexive(chosen)));
  Theorem in_family=fol_exists_intro(get_thm(member_law)->f,y,bool_implications_conjoin(logic_extract(local,set_in(y,pred)),reflexive));
  in_family=logic_rewrite_reverse(in_family,member_law);
  Theorem inclusion=rec_union_subset(k,chosen,in_family);
  Theorem domains=rec_compose(inclusion,fun_subset_domain(chosen,u));
  Theorem in_u=logic_apply(rec_compose(domains,set_subset_eliminate(y,fun_domain(chosen),fun_domain(u))),logic_and_right(selected));
  Theorem cover=set_subset_intro(pred,fun_domain(u),logic_curry(in_u));
  Symbol value=ctx_let(rec_pair(x,fun_restrict(u,pred)),f),h=fun_insert(u,x,value);
  Theorem extended=rec_compose(bool_implications_conjoin(solution,cover),rec_extend(u,f,x));
  Theorem contains=fun_projection_member(h,rec_pair(x,value),false,rec_insert_edge(u,x,value,guard));
  return rec_exists_intro(x,f,h,bool_implications_conjoin(extended,contains));
}
static Theorem recursion_existence(void) {
  Symbol f=Y;
  proof_profile_enter("recursive solutions exist: membership induction");
  Theorem universal=rec_induct(boolean.True,rec_exists(context.Bvar0,rec_rebase(f)),rec_existence_step,&f);
  Theorem result=fol_all_eliminate(universal,X);
  result=logic_close(match(result,rec_exists(X,f)));
  proof_profile_leave();
  return result;
}
static Theorem rec_restrict_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],f=v[1],a=v[2],r=fun_restrict(g,a),dom=fun_domain(g),rd=fun_domain(r);
  Symbol guard=and(rec_solution(g,f),and(transitive(a),set_subset(a,dom)));
  Theorem sg=logic_extract(guard,rec_solution(g,f)),gf=logic_and_left(sg);
  Theorem rf=rec_compose(gf,fun_restrict_function(g,a));
  Theorem inclusions[2];
  for (unsigned i=0;i<2;++i) {
    Symbol src=i?a:rd,dst=i?rd:a,w=set_subset_witness(src,dst),local=and(guard,set_in(w,src));
    Theorem law=fun_restrict_domain_membership(g,a,w),member;
    if (i) {
      Theorem original=logic_apply(rec_compose(logic_extract(local,set_subset(a,dom)),set_subset_eliminate(w,a,dom)),logic_extract(local,set_in(w,a)));
      member=logic_rewrite_reverse(bool_implications_conjoin(original,logic_extract(local,set_in(w,a))),law);
    } else member=logic_and_right(logic_rewrite(logic_extract(local,set_in(w,rd)),law));
    inclusions[i]=set_subset_intro(src,dst,logic_curry(member));
  }
  Theorem domain=logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(rd,a));
  Theorem trans=fol_predicate_congruence(domain,transitive(context.Bvar0));
  trans=match(trans,eq_value(transitive(rd),transitive(a)));
  trans=logic_eq_rewrite(logic_extract(guard,transitive(a)),logic_eq_symmetry(trans));
  Symbol formula=app(app(rec_solution(r,f),boolean.And).y,boolean.And).y,x=fol_witness(formula,false);
  Symbol local=and(guard,set_in(x,rd));
  Theorem member=logic_rewrite(logic_extract(local,set_in(x,rd)),fun_restrict_domain_membership(g,a,x));
  Theorem in_g=logic_and_left(member),in_a=logic_and_right(member);
  Theorem below=transitive_subset(a,x,logic_extract(local,transitive(a)),in_a);
  if(rec_descendants)below=apply_match(tc_fact(local,"tc-least",x,a),bool_implications_conjoin(below,logic_extract(local,transitive(a))));
  Theorem nested=rec_compose(below,fun_restrict_nested(g,rec_predecessors(x),a));
  Theorem value=rec_compose(bool_implications_conjoin(logic_weaken(local,gf),member),fun_restrict_value(g,a,x));
  ConditionalEquation rhs=conditional_let(conditional_argument(boolean.Pair,conditional_equation(nested),x,true),f);
  ConditionalEquation result=conditional_transitive(conditional_equation(value),conditional_equation(rec_at(logic_weaken(local,sg),g,f,x,in_g)));
  result=conditional_transitive(result,conditional_symmetry(rhs));
  Theorem all=fol_all_intro(formula,logic_curry(conditional_predicate(result)));
  Theorem solution=bool_implications_conjoin(rf,bool_implications_conjoin(trans,all));
  return theory_scratch_return(mark,bool_implications_conjoin(domain,solution));
}
static Theorem rec_restrict(Symbol g,Symbol f,Symbol a) {
  static const ProofRecipe r={.name="restrict a recursive solution.v1",.arity=3,.derive_many=rec_restrict_derive};
  const Symbol args[]={g,f,a}; return rec_recipe(&r,args);
}
static Symbol rec_chosen_body(Symbol x,Symbol f) {
  return and(eq_value(fun_domain(context.Bvar0),ctx_lift(closure(successor(x)))),rec_solution(context.Bvar0,rec_rebase(f)));
}
static Symbol rec_graph(Symbol x,Symbol f) { return quant_choice(rec_chosen_body(x,f)); }
static Symbol rec_value(Symbol x,Symbol f) { return fun_apply(rec_graph(x,f),x); }
static Theorem rec_chosen_properties_derive(const Symbol *v) {
  Symbol x=v[0],f=v[1];
  ScratchMark mark=theory_scratch_mark();
  Theorem existence=logic_from_truth(boolean.True,rec_property("recursion-existence",x,f));
  existence=match(existence,rec_exists(x,f));
  Symbol g=rec_witness(x,f),dom=fun_domain(g),a=closure(successor(x));
  Theorem parts=rec_compose(existence,rec_witness_properties(x,f));
  Theorem sg=logic_and_left(parts),member=logic_and_right(parts);
  Theorem below=transitive_subset(fun_domain(g),x,logic_and_left(logic_and_right(sg)),member);
  Symbol w=set_subset_witness(successor(x),dom),guard=set_in(w,successor(x));
  Theorem cases=logic_rewrite(logic_assume(guard),successor_equation(x,w));
  Symbol left=and(guard,set_in(w,x)),right=and(guard,eq_value(w,x));
  Theorem one=logic_apply(rec_compose(logic_from_truth(left,logic_close(below)),set_subset_eliminate(w,x,dom)),logic_extract(left,set_in(w,x)));
  Theorem two=logic_eq_rewrite(logic_from_truth(right,logic_close(member)),logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(right,eq_value(w,x))),dom,false));
  Theorem contains=logic_or_cases(cases,one,two);
  contains=set_subset_intro(successor(x),dom,logic_from_truth(boolean.True,proof_equation(contains)));
  Theorem least=logic_from_truth(boolean.True,property("tc-least",successor(x),dom));
  Theorem cover=apply_match(least,bool_implications_conjoin(contains,logic_and_left(logic_and_right(sg))));
  Theorem trans=logic_from_truth(boolean.True,property("tc-transitive",successor(x),successor(x)));
  Theorem restricted=rec_compose(bool_implications_conjoin(sg,bool_implications_conjoin(trans,cover)),rec_restrict(g,f,a));
  Symbol r=fun_restrict(g,a),target=quant_exists(rec_chosen_body(x,f));
  Theorem any=fol_exists_intro(target,r,restricted);
  Theorem chosen=fol_exists_eliminate(any);
  return theory_scratch_return(mark,match(chosen,and(eq_value(fun_domain(rec_graph(x,f)),a),rec_solution(rec_graph(x,f),f))));
}
static Theorem rec_chosen_properties(Symbol x,Symbol f) {
  static const ProofRecipe r={.name="chosen recursive solution properties.v1",.arity=3,.derive_many=rec_chosen_properties_derive};
  const Symbol args[]={x,f,Y}; return rec_recipe(&r,args);
}
static Theorem tc_recursion_domain(void) {
  Theorem properties=rec_chosen_properties(X,Y);
  return logic_close(fol_exists_intro(quant_exists(rec_chosen_body(X,Y)),rec_graph(X,Y),properties));
}
static Theorem rec_chosen_member(Symbol x,Symbol f,Theorem properties) {
  (void)f;
  Symbol guard=get_thm(properties)->x,a=closure(successor(x));
  Theorem contains=logic_from_truth(guard,property("tc-contains",successor(x),successor(x)));
  Theorem self=logic_from_truth(guard,self_successor(x));
  Theorem member=logic_apply(rec_compose(contains,set_subset_eliminate(x,successor(x),a)),self);
  return logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_left(properties)),x,true));
}
static Theorem membership_recursion(void) {
  Symbol x=X,f=Y,g=rec_graph(x,f),body=rec_value(context.Bvar0,rec_rebase(f));
  Theorem properties=rec_chosen_properties(x,f),sg=logic_and_right(properties);
  Theorem member=rec_chosen_member(x,f,properties),below=rec_domain_below(g,x,sg,member);
  Symbol agreement=all_in(x,eq_value(fun_apply(ctx_lift(g),context.Bvar0),body));
  Symbol y=fol_witness(agreement,false),guard=and(boolean.True,set_in(y,x));
  Theorem py=rec_chosen_properties(y,f);
  py=logic_from_truth(guard,logic_close(py));
  Theorem gy=logic_apply(rec_compose(logic_from_truth(guard,logic_close(below)),set_subset_eliminate(y,x,fun_domain(g))),logic_extract(guard,set_in(y,x)));
  Theorem same=rec_agree_at(g,rec_graph(y,f),f,y,logic_from_truth(guard,logic_close(sg)),logic_and_right(py),gy,rec_chosen_member(y,f,py));
  Theorem all=fol_all_intro(agreement,logic_curry(same));
  Theorem image=rec_compose(bool_implications_conjoin(logic_and_left(sg),bool_implications_conjoin(below,all)),fun_restrict_image(g,x,body));
  ConditionalEquation rhs=conditional_let(conditional_argument(boolean.Pair,conditional_equation(image),x,true),f);
  Theorem formula=conditional_predicate(conditional_transitive(conditional_equation(rec_at(sg,g,f,x,member)),rhs));
  return logic_close(formula);
}
static Symbol nat_rec_body(Symbol initial,Symbol f) {
  Symbol n=unary(boolean.P0,context.Bvar0),history=unary(boolean.P1,context.Bvar0),pred=set_bigunion(n);
  Symbol step=ctx_let(rec_pair(pred,fun_apply(history,pred)),rec_rebase(f));
  return ite(eq_value(n,boolean.False),ctx_lift(initial),step);
}
static Symbol rec_history(Symbol n,Symbol body) {
  return set_image(n,rec_pair(context.Bvar0,rec_value(context.Bvar0,rec_rebase(body))));
}
static Theorem nat_body_evaluate_derive(const Symbol *v) {
  Symbol initial=v[0],f=v[1],n=v[2],history=v[3],body=nat_rec_body(initial,f),pred=set_bigunion(n);
  Symbol rhs=ite(eq_value(n,boolean.False),initial,ctx_let(rec_pair(pred,fun_apply(history,pred)),f));
  Theorem result=fol_value(rec_pair(n,history),body);
  return proof_trans(result,fol_equal(get_thm(result)->f,rhs));
}
static Theorem nat_body_evaluate(Symbol initial,Symbol f,Symbol n,Symbol history) {
  static const ProofRecipe r={.name="natural recursion body evaluation.v1",.arity=4,.equation=true,.derive_many=nat_body_evaluate_derive};
  const Symbol args[]={initial,f,n,history}; return rec_recipe(&r,args);
}
static Theorem rec_formula(Symbol x,Symbol body) {
  Theorem result=property("membership-recursion",x,body);
  Symbol left=rec_value(x,body),right=ctx_let(rec_pair(x,rec_history(x,body)),body);
  result=proof_trans(result,fol_equal(get_thm(result)->f,eq_value(left,right)));
  return eq_eliminate(proof_as_application(result,equality_axioms.Eq,left,right));
}
static Theorem nat_recursion_zero(void) {
  Symbol body=nat_rec_body(X,Y),history=rec_history(boolean.False,body);
  Theorem result=rec_formula(boolean.False,body);
  result=proof_trans(result,nat_body_evaluate(X,Y,boolean.False,history));
  Symbol other=ctx_let(rec_pair(set_bigunion(boolean.False),fun_apply(history,set_bigunion(boolean.False))),Y);
  Theorem select=ite_rewrite(proof_equation_symm(eq_reflexive(boolean.False)),proof_refl(X),proof_refl(other));
  result=proof_trans(result,select);
  result=proof_trans(result,ite_true(X,other));
  return eq_introduce(result);
}
static Theorem predecessor_successor_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol n=v[0],sn=successor(n),pred=set_bigunion(sn),guard=transitive(n);
  Theorem inclusions[2];
  Symbol w=set_subset_witness(pred,n),local=and(guard,set_in(w,pred));
  Theorem origin=logic_rewrite(logic_extract(local,set_in(w,pred)),union_membership(w,sn));
  Symbol z=fol_witness(get_thm(origin)->y,true); origin=fol_exists_eliminate(origin);
  Theorem cases=logic_rewrite(logic_and_left(origin),successor_equation(n,z));
  Symbol old=and(local,set_in(z,n)),same=and(local,eq_value(z,n));
  Theorem left=transitive_member(n,z,w,logic_extract(old,guard),logic_extract(old,set_in(z,n)),logic_weaken(old,logic_and_right(origin)));
  Theorem right=logic_eq_rewrite(logic_weaken(same,logic_and_right(origin)),logic_eq_argument(sets.In,logic_extract(same,eq_value(z,n)),w,true));
  inclusions[0]=set_subset_intro(pred,n,logic_curry(logic_or_cases(cases,left,right)));
  w=set_subset_witness(n,pred); local=and(guard,set_in(w,n));
  Theorem law=union_membership(w,sn);
  Theorem member=fol_exists_intro(get_thm(law)->f,n,bool_implications_conjoin(logic_from_truth(local,self_successor(n)),logic_extract(local,set_in(w,n))));
  member=logic_rewrite_reverse(member,law);
  inclusions[1]=set_subset_intro(n,pred,logic_curry(member));
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(pred,n)));
}
static Theorem predecessor_successor(Symbol n) {
  static const ProofRecipe r={.name="union of successor of transitive set.v1",.arity=3,.derive_many=predecessor_successor_derive};
  const Symbol args[]={n,X,Y}; return rec_recipe(&r,args);
}
static Theorem rec_value_evaluate_derive(const Symbol *v) {
  Symbol x=v[0],f=v[1],body=rec_value(context.Bvar0,rec_rebase(f));
  Theorem value=fol_value(x,body);
  return proof_trans(value,fol_equal(get_thm(value)->f,rec_value(x,f)));
}
static Theorem rec_value_evaluate(Symbol x,Symbol f) {
  static const ProofRecipe r={.name="membership recursion body substitution.v1",.arity=3,.equation=true,.derive_many=rec_value_evaluate_derive};
  const Symbol args[]={x,f,Y}; return rec_recipe(&r,args);
}
static Theorem nat_recursion_successor(void) {
  Symbol initial=boolean.P0,n=boolean.P1,f=Y,guard=natural(n),sn=successor(n),body=nat_rec_body(initial,f);
  Symbol history=rec_history(sn,body),pred=set_bigunion(sn),c=eq_value(sn,boolean.False);
  Symbol step=ctx_let(rec_pair(pred,fun_apply(history,pred)),f),selected=ite(c,initial,step);
  Theorem formula=proof_trans(rec_formula(sn,body),nat_body_evaluate(initial,f,sn,history));
  ConditionalEquation result=conditional_equation(logic_from_truth(guard,proof_equation(eq_introduce(formula))));
  Theorem not_zero=set_member_nonempty(sn,n,logic_from_truth(guard,self_successor(n)));
  Symbol negative=unary(boolean.Not,c);
  Theorem branch=ite_rewrite(proof_refl(negative),proof_symm(ite_swap(c,step,initial)),proof_refl(step));
  branch=proof_trans(branch,ite_same_then(negative,step,initial,step));
  branch=proof_trans(branch,ite_diagonal(negative,step));
  ConditionalEquation choice=conditional_selection(negative,selected,step,branch);
  choice.condition=guard; choice.support=not_zero;
  if (!conditional_equations_are_ite()) choice=conditional_equation(conditional_predicate(choice));
  result=conditional_transitive(result,choice);
  Theorem nn=logic_rewrite(logic_assume(guard),natural_open(n));
  Theorem trans=match(logic_and_left(logic_and_left(nn)),transitive(n));
  Theorem predecessor=rec_compose(trans,predecessor_successor(n));
  Theorem changed=fol_object_congruence(predecessor,fun_apply(ctx_lift(history),context.Bvar0));
  changed=match(changed,eq_value(fun_apply(history,pred),fun_apply(history,n)));
  Symbol values=rec_value(context.Bvar0,rec_rebase(body));
  Theorem at_n=rec_compose(logic_from_truth(guard,self_successor(n)),fun_image_value(sn,values,n));
  at_n=logic_rewrite(at_n,proof_congruence(equality_axioms.Eq,proof_refl(fun_apply(history,n)),rec_value_evaluate(n,body)));
  Theorem previous=logic_eq_transitive(changed,at_n);
  ConditionalEquation argument=conditional_congruence(boolean.Pair,conditional_equation(predecessor),conditional_equation(previous));
  result=conditional_transitive(result,conditional_let(argument,f));
  return conditional_predicate(result);
}
