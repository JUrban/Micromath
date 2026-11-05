#include "prover/sets/graphs.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"
#include "prover/logic/ite-rewrite.h"

static Symbol and(Symbol a,Symbol b) { return term(boolean.And,a,b); }
static Symbol implies(Symbol a,Symbol b) { return term(boolean.Impl,a,b); }
static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol pair(Symbol a,Symbol b) { return term(boolean.Pair,a,b); }
static Symbol all_in(Symbol a,Symbol p) { return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),p); }
static Symbol shape(Symbol e) { return eq_value(e,pair(p0(e),p1(e))); }
static Symbol unique(Symbol graph,bool injective) {
  Symbol key=injective ? boolean.P1 : boolean.P0, value=injective ? boolean.P0 : boolean.P1;
  Symbol e=p0(context.Bvar0), d=p1(context.Bvar0);
  return quant_all_implies(and(set_in(e,ctx_lift(graph)),set_in(d,ctx_lift(graph))),
    implies(eq_value(unary(key,e),unary(key,d)),eq_value(unary(value,e),unary(value,d))));
}
static Theorem refl(Symbol guard,Symbol value) {
  return logic_from_truth(guard,proof_equation(eq_reflexive(value)));
}
Symbol fun_domain(Symbol graph) { return set_image(graph,p0(context.Bvar0)); }
Symbol fun_image(Symbol graph) { return set_image(graph,p1(context.Bvar0)); }
Symbol fun_relation(Symbol graph) { return all_in(graph,shape(context.Bvar0)); }
Symbol fun_function(Symbol graph) { return and(fun_relation(graph),unique(graph,false)); }

/* Introduce/eliminate the existential defining a projection image. */
Theorem fun_projection_intro(Symbol graph, Symbol x, Symbol e, bool second,
                             Theorem member, Theorem equality) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=second ? p1(context.Bvar0) : p0(context.Bvar0);
  Theorem law=set_image_membership(x,graph,body);
  Theorem result=fol_exists_intro(get_thm(law)->f,e,bool_implications_conjoin(member,equality));
  return theory_scratch_return(mark,logic_rewrite_reverse(result,law));
}
Theorem fun_projection_member(Symbol graph, Symbol e, bool second, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Symbol value=second ? p1(e) : p0(e);
  return theory_scratch_return(mark,fun_projection_intro(graph,value,e,second,member,
    refl(get_thm(member)->x,value)));
}
Theorem fun_projection_witness(Symbol graph, Symbol x, bool second, Theorem member, Symbol *w) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=second ? p1(context.Bvar0) : p0(context.Bvar0);
  Theorem exists=logic_rewrite(member,set_image_membership(x,graph,body));
  *w=fol_witness(get_thm(exists)->y,true);
  return theory_scratch_return(mark,fol_exists_eliminate(exists));
}

static Symbol application_body(Symbol graph,Symbol x) {
  return set_in(pair(ctx_lift(x),context.Bvar0),ctx_lift(graph));
}
Symbol fun_apply(Symbol graph,Symbol x) { return quant_choice(application_body(graph,x)); }
Symbol fun_restrict(Symbol graph,Symbol domain) {
  return set_select(graph,set_in(p0(context.Bvar0),ctx_lift(domain)));
}
static Theorem apply_edge_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],guard=and(fun_function(g),set_in(x,fun_domain(g))), e;
  Theorem function=logic_extract(guard,fun_function(g));
  Theorem parts=fun_projection_witness(g,x,false,logic_extract(guard,set_in(x,fun_domain(g))),&e);
  Theorem member=logic_and_left(parts);
  Theorem shaped=logic_apply(fol_all_eliminate(logic_and_left(function),e),member);
  ConditionalEquation key=conditional_equation(logic_and_right(parts));
  ConditionalEquation coordinates=conditional_congruence(boolean.Pair,key,conditional_refl(guard,p1(e)));
  coordinates=conditional_transitive(coordinates,conditional_symmetry(conditional_equation(shaped)));
  Theorem candidate=conditional_truth(member,
    conditional_argument(sets.In,conditional_symmetry(coordinates),g,false));
  Theorem exists=fol_exists_intro(quant_exists(application_body(g,x)),p1(e),candidate);
  return theory_scratch_return(mark,fol_exists_eliminate(exists));
}
Theorem fun_apply_edge(Symbol graph,Symbol x) {
  static const ProofRecipe recipe={.name="graph application edge.v1",.arity=2,.derive_many=apply_edge_derive};
  const Symbol args[]={graph,x}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem apply_value_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],edge=pair(x,y),guard=and(fun_function(g),set_in(edge,g));
  Theorem function=logic_extract(guard,fun_function(g)), member=logic_extract(guard,set_in(edge,g));
  Theorem domain=fun_projection_member(g,edge,false,member);
  Theorem chosen=bool_implication_transitive(bool_implications_conjoin(function,domain),fun_apply_edge(g,x));
  Theorem law=fol_all_eliminate(logic_and_right(function),pair(pair(x,fun_apply(g,x)),edge));
  law=logic_apply(law,bool_implications_conjoin(chosen,member));
  return theory_scratch_return(mark,logic_apply(law,refl(guard,x)));
}
Theorem fun_apply_value(Symbol graph,Symbol x,Symbol y) {
  static const ProofRecipe recipe={.name="graph application value.v1",.arity=3,.derive_many=apply_value_derive};
  const Symbol args[]={graph,x,y}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem edge_description_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],e=v[1],guard=and(fun_function(g),set_in(e,g));
  Theorem function=logic_extract(guard,fun_function(g)), member=logic_extract(guard,set_in(e,g));
  Theorem shaped=logic_apply(fol_all_eliminate(logic_and_left(function),e),member);
  ConditionalEquation shape=conditional_equation(shaped);
  Theorem canonical=conditional_truth(member,conditional_argument(sets.In,shape,g,false));
  Theorem value=bool_implication_transitive(bool_implications_conjoin(function,canonical),fun_apply_value(g,p0(e),p1(e)));
  ConditionalEquation result=conditional_congruence(boolean.Pair,conditional_refl(guard,p0(e)),
    conditional_symmetry(conditional_equation(value)));
  return theory_scratch_return(mark,conditional_predicate(conditional_transitive(shape,result)));
}
Theorem fun_edge_description(Symbol graph,Symbol edge) {
  static const ProofRecipe recipe={.name="graph edge description.v1",.arity=2,.derive_many=edge_description_derive};
  const Symbol args[]={graph,edge}; return proof_recipe_apply_many(&recipe,args);
}

static Theorem restrict_membership_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],e=v[2],body=set_in(p0(context.Bvar0),ctx_lift(a));
  Theorem result=set_select_membership(e,g,body);
  result=proof_trans(result,proof_congruence(boolean.And,proof_refl(set_in(e,g)),fol_evaluate(e,body)));
  return theory_scratch_return(mark,result);
}
Theorem fun_restrict_membership(Symbol graph,Symbol domain,Symbol edge) {
  static const ProofRecipe recipe={.name="graph restriction membership.v1",.arity=3,.equation=true,.derive_many=restrict_membership_derive};
  const Symbol args[]={graph,domain,edge}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem subset_function_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],h=v[1],guard=and(set_subset(g,h),fun_function(h));
  Symbol relation=fun_relation(g),e=fol_witness(relation,false),local=and(guard,set_in(e,g));
  Theorem in_h=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(g,h)),set_subset_eliminate(e,g,h)),logic_extract(local,set_in(e,g)));
  Theorem shaped=logic_apply(fol_all_eliminate(logic_and_left(logic_extract(local,fun_function(h))),e),in_h);
  Theorem relates=fol_all_intro(relation,logic_curry(shaped));
  Symbol uniqueness=unique(g,false),both=fol_witness(uniqueness,false),p=p0(both),q=p1(both);
  Symbol members=and(set_in(p,g),set_in(q,g)),key=eq_value(p0(p),p0(q));
  local=and(and(guard,members),key);
  Theorem in_p=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(g,h)),set_subset_eliminate(p,g,h)),logic_extract(local,set_in(p,g)));
  Theorem in_q=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(g,h)),set_subset_eliminate(q,g,h)),logic_extract(local,set_in(q,g)));
  Theorem law=fol_all_eliminate(logic_and_right(logic_extract(local,fun_function(h))),both);
  law=logic_apply(logic_apply(law,bool_implications_conjoin(in_p,in_q)),logic_extract(local,key));
  law=fol_all_intro(uniqueness,logic_curry(logic_curry(law)));
  return theory_scratch_return(mark,bool_implications_conjoin(relates,law));
}
Theorem fun_subset_function(Symbol subgraph,Symbol graph) {
  static const ProofRecipe recipe={.name="subgraph is function.v1",.arity=2,.derive_many=subset_function_derive};
  const Symbol args[]={subgraph,graph}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_function_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],guard=fun_function(g);
  Theorem subset=logic_from_truth(guard,set_select_subset(g,set_in(p0(context.Bvar0),ctx_lift(a))));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(subset,logic_assume(guard)),fun_subset_function(fun_restrict(g,a),g));
  return theory_scratch_return(mark,result);
}
Theorem fun_restrict_function(Symbol graph,Symbol domain) {
  static const ProofRecipe recipe={.name="restriction is function.v1",.arity=2,.derive_many=restrict_function_derive};
  const Symbol args[]={graph,domain}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_value_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],x=v[2],guard=and(fun_function(g),and(set_in(x,fun_domain(g)),set_in(x,a)));
  Theorem function=logic_extract(guard,fun_function(g));
  Theorem edge=bool_implication_transitive(bool_implications_conjoin(function,logic_extract(guard,set_in(x,fun_domain(g)))),fun_apply_edge(g,x));
  Symbol value=fun_apply(g,x),r=fun_restrict(g,a);
  edge=logic_rewrite_reverse(bool_implications_conjoin(edge,logic_extract(guard,set_in(x,a))),fun_restrict_membership(g,a,pair(x,value)));
  Theorem restricted=bool_implication_transitive(function,fun_restrict_function(g,a));
  return theory_scratch_return(mark,bool_implication_transitive(bool_implications_conjoin(restricted,edge),fun_apply_value(r,x,value)));
}
Theorem fun_restrict_value(Symbol graph,Symbol domain,Symbol x) {
  static const ProofRecipe recipe={.name="restriction application.v1",.arity=3,.derive_many=restrict_value_derive};
  const Symbol args[]={graph,domain,x}; return proof_recipe_apply_many(&recipe,args);
}
/* Projection images commute with restriction without any functionality
 * assumption: use the original edge witness in both directions. */
static Theorem restrict_domain_membership_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],x=v[2],r=fun_restrict(g,a);
  Symbol left=set_in(x,fun_domain(r)),right=and(set_in(x,fun_domain(g)),set_in(x,a)),e;
  Theorem witness=fun_projection_witness(r,x,false,logic_assume(left),&e);
  Theorem member=logic_rewrite(logic_and_left(witness),fun_restrict_membership(g,a,e));
  Theorem in_g=fun_projection_intro(g,x,e,false,logic_and_left(member),logic_and_right(witness));
  ConditionalEquation same=conditional_symmetry(conditional_equation(logic_and_right(witness)));
  Theorem in_a=conditional_truth(logic_and_right(member),conditional_argument(sets.In,same,a,false));
  Theorem forward=bool_implications_conjoin(in_g,in_a);
  witness=fun_projection_witness(g,x,false,logic_extract(right,set_in(x,fun_domain(g))),&e);
  same=conditional_equation(logic_and_right(witness));
  in_a=conditional_truth(logic_extract(right,set_in(x,a)),conditional_argument(sets.In,same,a,false));
  member=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(witness),in_a),fun_restrict_membership(g,a,e));
  Theorem backward=fun_projection_intro(r,x,e,false,member,logic_and_right(witness));
  return theory_scratch_return(mark,bool_implies_antisymm(forward,backward));
}
Theorem fun_restrict_domain_membership(Symbol graph,Symbol domain,Symbol x) {
  static const ProofRecipe recipe={.name="graph restriction domain membership equation.v1",.arity=3,.equation=true,.derive_many=restrict_domain_membership_derive};
  const Symbol args[]={graph,domain,x}; return proof_recipe_apply_many(&recipe,args);
}
Theorem fun_restrict_domain(Symbol graph,Symbol domain,Symbol x) {
  ScratchMark mark=theory_scratch_mark();
  Theorem equality=proof_equation(eq_introduce(fun_restrict_domain_membership(graph,domain,x)));
  return theory_scratch_return(mark,logic_from_truth(fun_function(graph),equality));
}

static Theorem equal_restriction_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],h=v[1],a=v[2];
  Symbol agreement=all_in(a,eq_value(fun_apply(ctx_lift(g),context.Bvar0),fun_apply(ctx_lift(h),context.Bvar0)));
  Symbol guard=and(and(fun_function(g),fun_function(h)),
    and(and(set_subset(a,fun_domain(g)),set_subset(a,fun_domain(h))),agreement));
  Theorem inclusions[2];
  for (unsigned i=0;i<2;++i) {
    Symbol source=i?h:g,target=i?g:h;
    Symbol r=fun_restrict(source,a),s=fun_restrict(target,a),e=set_subset_witness(r,s),x=p0(e);
    Symbol local=and(guard,set_in(e,r));
    Theorem parts=logic_rewrite(logic_extract(local,set_in(e,r)),fun_restrict_membership(source,a,e));
    Theorem in_source=logic_and_left(parts),in_a=logic_and_right(parts);
    Theorem domain=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(a,fun_domain(target))),
      set_subset_eliminate(x,a,fun_domain(target))),in_a);
    Theorem edge=bool_implication_transitive(bool_implications_conjoin(logic_extract(local,fun_function(target)),domain),fun_apply_edge(target,x));
    Theorem equal=fol_all_eliminate(logic_extract(local,agreement),x);
    Symbol wanted=implies(set_in(x,a),eq_value(fun_apply(g,x),fun_apply(h,x)));
    equal=logic_rewrite(equal,fol_equal(get_thm(equal)->y,wanted));
    equal=logic_apply(equal,in_a);
    if (i) equal=logic_eq_symmetry(equal);
    Theorem description=bool_implication_transitive(bool_implications_conjoin(logic_extract(local,fun_function(source)),in_source),fun_edge_description(source,e));
    ConditionalEquation coordinate=conditional_argument(boolean.Pair,conditional_equation(equal),x,true);
    ConditionalEquation canonical=conditional_transitive(conditional_equation(description),coordinate);
    edge=conditional_truth(edge,conditional_argument(sets.In,conditional_symmetry(canonical),target,false));
    Theorem result=logic_rewrite_reverse(bool_implications_conjoin(edge,in_a),fun_restrict_membership(target,a,e));
    inclusions[i]=set_subset_intro(r,s,logic_curry(result));
  }
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),
    set_extensionality(fun_restrict(g,a),fun_restrict(h,a))));
}
Theorem fun_restrict_equal(Symbol graph,Symbol other,Symbol domain) {
  static const ProofRecipe recipe={.name="equal restrictions by values.v1",.arity=3,.derive_many=equal_restriction_derive};
  const Symbol args[]={graph,other,domain}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_nested_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],b=v[2],guard=set_subset(a,b);
  Symbol left=fun_restrict(fun_restrict(g,b),a),right=fun_restrict(g,a);
  Theorem inclusions[2];
  for (unsigned i=0;i<2;++i) {
    Symbol src=i?right:left,dst=i?left:right,e=set_subset_witness(src,dst),local=and(guard,set_in(e,src));
    Theorem parts=logic_rewrite(logic_extract(local,set_in(e,src)),
      fun_restrict_membership(i?g:fun_restrict(g,b),a,e));
    Theorem member=logic_and_left(parts),in_a=logic_and_right(parts);
    if (i) {
      Theorem in_b=logic_apply(bool_implication_transitive(logic_extract(local,guard),set_subset_eliminate(p0(e),a,b)),in_a);
      member=logic_rewrite_reverse(bool_implications_conjoin(member,in_b),fun_restrict_membership(g,b,e));
    } else member=logic_and_left(logic_rewrite(member,fun_restrict_membership(g,b,e)));
    Theorem result=logic_rewrite_reverse(bool_implications_conjoin(member,in_a),fun_restrict_membership(i?fun_restrict(g,b):g,a,e));
    inclusions[i]=set_subset_intro(src,dst,logic_curry(result));
  }
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(left,right)));
}
Theorem fun_restrict_nested(Symbol graph,Symbol inner,Symbol outer) {
  static const ProofRecipe recipe={.name="nested graph restriction.v1",.arity=3,.derive_many=restrict_nested_derive};
  const Symbol args[]={graph,inner,outer}; return proof_recipe_apply_many(&recipe,args);
}
Theorem fun_subset_domain(Symbol g,Symbol h) {
  return set_image_monotone(g,h,p0(context.Bvar0));
}
static Theorem subset_value_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],h=v[1],x=v[2],guard=and(fun_function(h),and(set_subset(g,h),set_in(x,fun_domain(g))));
  Theorem inclusion=logic_extract(guard,set_subset(g,h)),hf=logic_extract(guard,fun_function(h));
  Theorem gf=bool_implication_transitive(bool_implications_conjoin(inclusion,hf),fun_subset_function(g,h));
  Theorem edge=bool_implication_transitive(bool_implications_conjoin(gf,logic_extract(guard,set_in(x,fun_domain(g)))),fun_apply_edge(g,x));
  Symbol value=fun_apply(g,x),e=pair(x,value);
  edge=logic_apply(bool_implication_transitive(inclusion,set_subset_eliminate(e,g,h)),edge);
  Theorem result=bool_implication_transitive(bool_implications_conjoin(hf,edge),fun_apply_value(h,x,value));
  return theory_scratch_return(mark,logic_eq_symmetry(result));
}
Theorem fun_subset_value(Symbol g,Symbol h,Symbol x) {
  static const ProofRecipe recipe={.name="subgraph application.v1",.arity=3,.derive_many=subset_value_derive};
  const Symbol args[]={g,h,x}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_subgraph_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],h=v[1],a=v[2],guard=and(fun_function(h),and(set_subset(g,h),set_subset(a,fun_domain(g))));
  Theorem hf=logic_extract(guard,fun_function(h)),inclusion=logic_extract(guard,set_subset(g,h));
  Theorem gf=bool_implication_transitive(bool_implications_conjoin(inclusion,hf),fun_subset_function(g,h));
  Symbol r=fun_restrict(g,a),s=fun_restrict(h,a);
  /* One inclusion follows directly from g subset h. For the other, the
   * smaller graph already supplies an edge at every key in a; uniqueness in
   * h identifies it with the edge being tested. No quantified agreement
   * formula or separate containment in domain(h) is needed. */
  Theorem inclusions[2];
  for (unsigned i=0;i<2;++i) {
    Symbol src=i?s:r,dst=i?r:s,e=set_subset_witness(src,dst),x=p0(e),local=and(guard,set_in(e,src));
    Theorem parts=logic_rewrite(logic_extract(local,set_in(e,src)),fun_restrict_membership(i?h:g,a,e));
    Theorem member=logic_and_left(parts),in_a=logic_and_right(parts);
    if (!i) member=logic_apply(bool_implication_transitive(logic_weaken(local,inclusion),set_subset_eliminate(e,g,h)),member);
    else {
      Theorem domain=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(a,fun_domain(g))),set_subset_eliminate(x,a,fun_domain(g))),in_a);
      Theorem edge=bool_implication_transitive(bool_implications_conjoin(logic_weaken(local,gf),domain),fun_apply_edge(g,x));
      Theorem values=bool_implication_transitive(bool_implications_conjoin(logic_weaken(local,hf),bool_implications_conjoin(logic_weaken(local,inclusion),domain)),fun_subset_value(g,h,x));
      Theorem description=bool_implication_transitive(bool_implications_conjoin(logic_weaken(local,hf),member),fun_edge_description(h,e));
      ConditionalEquation coordinate=conditional_argument(boolean.Pair,conditional_symmetry(conditional_equation(values)),x,true);
      ConditionalEquation canonical=conditional_transitive(conditional_equation(description),coordinate);
      member=conditional_truth(edge,conditional_argument(sets.In,conditional_symmetry(canonical),g,false));
    }
    member=logic_rewrite_reverse(bool_implications_conjoin(member,in_a),fun_restrict_membership(i?g:h,a,e));
    inclusions[i]=set_subset_intro(src,dst,logic_curry(member));
  }
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(r,s)));
}
Theorem fun_restrict_subgraph(Symbol g,Symbol h,Symbol a) {
  static const ProofRecipe recipe={.name="restriction of a subgraph.v1",.arity=3,.derive_many=restrict_subgraph_derive};
  const Symbol args[]={g,h,a}; return proof_recipe_apply_many(&recipe,args);
}

Symbol fun_insert(Symbol g,Symbol x,Symbol y) { return set_union2(g,set_singleton(pair(x,y))); }
static Theorem insert_member_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],e=v[3];
  Theorem result=set_union2_membership(e,g,set_singleton(pair(x,y)));
  result=proof_trans(result,proof_congruence(boolean.Or,proof_refl(set_in(e,g)),set_singleton_membership(e,pair(x,y))));
  return theory_scratch_return(mark,result);
}
Theorem fun_insert_membership(Symbol g,Symbol x,Symbol y,Symbol e) {
  static const ProofRecipe recipe={.name="inserted graph edge membership.v1",.arity=4,.equation=true,.derive_many=insert_member_derive};
  const Symbol args[]={g,x,y,e}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem insert_subset_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],h=fun_insert(g,x,y),w=set_subset_witness(g,h),member=set_in(w,g);
  Theorem result=logic_or_intro(logic_assume(member),eq_value(w,pair(x,y)),false);
  result=logic_rewrite_reverse(result,fun_insert_membership(g,x,y,w));
  return theory_scratch_return(mark,logic_close(set_subset_intro(g,h,logic_from_truth(boolean.True,proof_equation(result)))));
}
Theorem fun_insert_subset(Symbol g,Symbol x,Symbol y) {
  static const ProofRecipe recipe={.name="graph insertion contains original.v1",.arity=3,.equation=true,.derive_many=insert_subset_derive};
  const Symbol args[]={g,x,y}; return proof_recipe_apply_many(&recipe,args);
}
/* Under the compatibility condition, every edge (old or new) has the
 * indicated value at the new key. Used twice to prove uniqueness. */
static Theorem insert_edge_value(Symbol g,Symbol x,Symbol y,Symbol e,Theorem function,Theorem compatible,Theorem member,Theorem key) {
  Symbol guard=get_thm(function)->x,old=set_in(e,g),fresh=eq_value(e,pair(x,y));
  Theorem cases=logic_rewrite(member,fun_insert_membership(g,x,y,e));
  Symbol local=and(guard,old);
  Theorem domain=fun_projection_member(g,e,false,logic_extract(local,old));
  Theorem at_x=logic_eq_rewrite(domain,logic_eq_argument(sets.In,logic_weaken(local,key),fun_domain(g),false));
  Theorem target=logic_apply(logic_weaken(local,compatible),at_x);
  Theorem shaped=logic_apply(fol_all_eliminate(logic_and_left(logic_weaken(local,function)),e),logic_extract(local,old));
  ConditionalEquation edge=conditional_transitive(conditional_equation(shaped),
      conditional_argument(boolean.Pair,conditional_equation(logic_weaken(local,key)),p1(e),false));
  Theorem canonical=conditional_truth(logic_extract(local,old),conditional_argument(sets.In,edge,g,false));
  Theorem value=bool_implication_transitive(bool_implications_conjoin(logic_weaken(local,function),canonical),fun_apply_value(g,x,p1(e)));
  Theorem left=logic_eq_transitive(logic_eq_symmetry(value),target);
  local=and(guard,fresh);
  Theorem right=logic_eq_argument(boolean.P1,logic_extract(local,fresh),e,false);
  /* Unary projection ignores its second argument. */
  right=logic_rewrite(right,fol_equal(get_thm(right)->y,eq_value(p1(e),y)));
  return logic_or_cases(cases,left,right);
}
static Theorem insert_function_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],h=fun_insert(g,x,y);
  Symbol compatible=implies(set_in(x,fun_domain(g)),eq_value(fun_apply(g,x),y)),guard=and(fun_function(g),compatible);
  Symbol relation=fun_relation(h),e=fol_witness(relation,false),local=and(guard,set_in(e,h));
  Theorem cases=logic_rewrite(logic_extract(local,set_in(e,h)),fun_insert_membership(g,x,y,e));
  Symbol old=and(local,set_in(e,g)),fresh=and(local,eq_value(e,pair(x,y)));
  Theorem left=logic_apply(fol_all_eliminate(logic_and_left(logic_extract(old,fun_function(g))),e),logic_extract(old,set_in(e,g)));
  Theorem right=fol_predicate_congruence(logic_eq_symmetry(logic_extract(fresh,eq_value(e,pair(x,y)))),shape(context.Bvar0));
  right=logic_eq_rewrite(refl(fresh,pair(x,y)),right);
  Theorem rel=fol_all_intro(relation,logic_curry(logic_or_cases(cases,left,right)));
  Symbol uniqueness=unique(h,false),w=fol_witness(uniqueness,false),a=p0(w),b=p1(w);
  Symbol members=and(set_in(a,h),set_in(b,h)),key=eq_value(p0(a),p0(b));
  local=and(and(guard,members),key);
  cases=logic_rewrite(logic_extract(local,set_in(a,h)),fun_insert_membership(g,x,y,a));
  old=and(local,set_in(a,g)); fresh=and(local,eq_value(a,pair(x,y)));
  Theorem bcases=logic_rewrite(logic_extract(old,set_in(b,h)),fun_insert_membership(g,x,y,b));
  Symbol both=and(old,set_in(b,g));
  Theorem law=fol_all_eliminate(logic_and_right(logic_extract(both,fun_function(g))),w);
  left=logic_apply(logic_apply(law,bool_implications_conjoin(logic_extract(both,set_in(a,g)),logic_extract(both,set_in(b,g)))),logic_extract(both,key));
  Symbol newer=and(old,eq_value(b,pair(x,y)));
  Theorem bx=logic_eq_argument(boolean.P0,logic_extract(newer,eq_value(b,pair(x,y))),b,false);
  bx=logic_rewrite(bx,fol_equal(get_thm(bx)->y,eq_value(p0(b),x)));
  Theorem ax=logic_eq_transitive(logic_extract(newer,key),bx);
  Theorem av=insert_edge_value(g,x,y,a,logic_extract(newer,fun_function(g)),logic_extract(newer,compatible),logic_extract(newer,set_in(a,h)),ax);
  Theorem bv=logic_eq_argument(boolean.P1,logic_extract(newer,eq_value(b,pair(x,y))),b,false);
  bv=logic_rewrite(bv,fol_equal(get_thm(bv)->y,eq_value(p1(b),y)));
  right=logic_eq_transitive(av,logic_eq_symmetry(bv));
  Theorem first=logic_or_cases(bcases,left,right);
  ax=logic_eq_argument(boolean.P0,logic_extract(fresh,eq_value(a,pair(x,y))),a,false);
  ax=logic_rewrite(ax,fol_equal(get_thm(ax)->y,eq_value(p0(a),x)));
  bx=logic_eq_transitive(logic_eq_symmetry(logic_extract(fresh,key)),ax);
  bv=insert_edge_value(g,x,y,b,logic_extract(fresh,fun_function(g)),logic_extract(fresh,compatible),logic_extract(fresh,set_in(b,h)),bx);
  av=logic_eq_argument(boolean.P1,logic_extract(fresh,eq_value(a,pair(x,y))),a,false);
  av=logic_rewrite(av,fol_equal(get_thm(av)->y,eq_value(p1(a),y)));
  Theorem second=logic_eq_transitive(av,logic_eq_symmetry(bv));
  Theorem uniq=fol_all_intro(uniqueness,logic_curry(logic_curry(logic_or_cases(cases,first,second))));
  return theory_scratch_return(mark,bool_implications_conjoin(rel,uniq));
}
Theorem fun_insert_function(Symbol g,Symbol x,Symbol y) {
  static const ProofRecipe recipe={.name="compatible graph insertion.v1",.arity=3,.derive_many=insert_function_derive};
  const Symbol args[]={g,x,y}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem insert_domain_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],z=v[3],h=fun_insert(g,x,y),edge=pair(x,y);
  Symbol left=set_in(z,fun_domain(h)),right=term(boolean.Or,set_in(z,fun_domain(g)),eq_value(z,x)),e;
  Theorem parts=fun_projection_witness(h,z,false,logic_assume(left),&e);
  Theorem cases=logic_rewrite(logic_and_left(parts),fun_insert_membership(g,x,y,e));
  Symbol old=and(left,set_in(e,g)),fresh=and(left,eq_value(e,edge));
  Theorem a=fun_projection_intro(g,z,e,false,logic_extract(old,set_in(e,g)),logic_weaken(old,logic_and_right(parts)));
  a=logic_or_intro(a,eq_value(z,x),false);
  Theorem key=logic_eq_argument(boolean.P0,logic_extract(fresh,eq_value(e,edge)),e,false);
  key=logic_rewrite(key,fol_equal(get_thm(key)->y,eq_value(p0(e),x)));
  Theorem b=logic_eq_transitive(logic_weaken(fresh,logic_and_right(parts)),key);
  b=logic_or_intro(b,set_in(z,fun_domain(g)),true);
  Theorem forward=logic_or_cases(cases,a,b);
  old=and(right,set_in(z,fun_domain(g))); fresh=and(right,eq_value(z,x));
  a=logic_apply(logic_from_truth(old,proof_equation(fun_subset_domain(g,h))),logic_from_truth(old,fun_insert_subset(g,x,y)));
  a=logic_apply(bool_implication_transitive(a,set_subset_eliminate(z,fun_domain(g),fun_domain(h))),logic_extract(old,set_in(z,fun_domain(g))));
  Theorem in_h=logic_rewrite_reverse(logic_or_intro(refl(fresh,edge),set_in(edge,g),true),fun_insert_membership(g,x,y,edge));
  b=fun_projection_member(h,edge,false,in_h);
  b=logic_eq_rewrite(b,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(fresh,eq_value(z,x))),fun_domain(h),false));
  Theorem backward=logic_or_cases(logic_assume(right),a,b);
  return theory_scratch_return(mark,bool_implies_antisymm(forward,backward));
}
Theorem fun_insert_domain(Symbol g,Symbol x,Symbol y,Symbol z) {
  static const ProofRecipe recipe={.name="graph insertion domain.v1",.arity=4,.equation=true,.derive_many=insert_domain_derive};
  const Symbol args[]={g,x,y,z}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_image_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],body=v[2],r=fun_restrict(g,a),image_body=pair(context.Bvar0,body),im=set_image(a,image_body);
  Symbol agreement=all_in(a,eq_value(fun_apply(ctx_lift(g),context.Bvar0),body));
  Symbol guard=and(fun_function(g),and(set_subset(a,fun_domain(g)),agreement));
  Symbol e=set_subset_witness(r,im),local=and(guard,set_in(e,r)),x=p0(e);
  Theorem member=logic_rewrite(logic_extract(local,set_in(e,r)),fun_restrict_membership(g,a,e));
  Theorem value=logic_apply(fol_all_eliminate(logic_extract(local,agreement),x),logic_and_right(member));
  Symbol evaluated=get_thm(fol_value(x,body))->f;
  value=logic_rewrite(value,fol_equal(get_thm(value)->y,eq_value(fun_apply(g,x),evaluated)));
  Theorem description=bool_implication_transitive(bool_implications_conjoin(logic_extract(local,fun_function(g)),logic_and_left(member)),fun_edge_description(g,e));
  ConditionalEquation edge=conditional_transitive(conditional_equation(description),conditional_argument(boolean.Pair,conditional_equation(value),x,true));
  Theorem law=set_image_membership(e,a,image_body);
  Theorem one=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_right(member),conditional_predicate(edge)));
  one=logic_rewrite_reverse(one,law);
  one=set_subset_intro(r,im,logic_curry(one));
  e=set_subset_witness(im,r); local=and(guard,set_in(e,im));
  law=set_image_membership(e,a,image_body);
  Theorem origin=logic_rewrite(logic_extract(local,set_in(e,im)),law);
  x=fol_witness(get_thm(origin)->y,true); origin=fol_exists_eliminate(origin);
  evaluated=get_thm(fol_value(x,body))->f;
  origin=logic_rewrite(origin,fol_equal(get_thm(origin)->y,and(set_in(x,a),eq_value(e,pair(x,evaluated)))));
  Theorem in_a=logic_and_left(origin);
  Theorem domain=logic_apply(bool_implication_transitive(logic_extract(local,set_subset(a,fun_domain(g))),set_subset_eliminate(x,a,fun_domain(g))),in_a);
  Theorem in_g=bool_implication_transitive(bool_implications_conjoin(logic_extract(local,fun_function(g)),domain),fun_apply_edge(g,x));
  value=logic_apply(fol_all_eliminate(logic_extract(local,agreement),x),in_a);
  value=logic_rewrite(value,fol_equal(get_thm(value)->y,eq_value(fun_apply(g,x),evaluated)));
  edge=conditional_transitive(conditional_argument(boolean.Pair,conditional_equation(value),x,true),conditional_symmetry(conditional_equation(logic_and_right(origin))));
  in_g=conditional_truth(in_g,conditional_argument(sets.In,edge,g,false));
  Theorem key=logic_eq_argument(boolean.P0,logic_and_right(origin),e,false);
  key=logic_rewrite(key,fol_equal(get_thm(key)->y,eq_value(p0(e),x)));
  in_a=logic_eq_rewrite(in_a,logic_eq_argument(sets.In,logic_eq_symmetry(key),a,false));
  Theorem two=logic_rewrite_reverse(bool_implications_conjoin(in_g,in_a),fun_restrict_membership(g,a,e));
  two=set_subset_intro(im,r,logic_curry(two));
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(one,two),set_extensionality(r,im)));
}
Theorem fun_restrict_image(Symbol g,Symbol a,Symbol body) {
  static const ProofRecipe recipe={.name="restriction as an image of values.v1",.arity=3,.derive_many=restrict_image_derive};
  const Symbol args[]={g,a,body}; return proof_recipe_apply_many(&recipe,args);
}
/* Image of the graph map x |-> pair(x,F(x)). Its function property uses
 * substitution in let; F needs no independently assumed congruence law. */
static Theorem image_function_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0],body=v[1],map=pair(context.Bvar0,body),g=set_image(a,map);
  Symbol relation=fun_relation(g),e=fol_witness(relation,false),guard=set_in(e,g);
  Theorem origin=logic_rewrite(logic_assume(guard),set_image_membership(e,a,map));
  Symbol x=fol_witness(get_thm(origin)->y,true); origin=fol_exists_eliminate(origin);
  Symbol value=get_thm(fol_value(x,body))->f,edge=pair(x,value);
  origin=logic_rewrite(origin,fol_equal(get_thm(origin)->y,and(set_in(x,a),eq_value(e,edge))));
  Theorem shaped=fol_predicate_congruence(logic_eq_symmetry(logic_and_right(origin)),shape(context.Bvar0));
  shaped=logic_eq_rewrite(refl(guard,edge),shaped);
  Theorem rel=fol_all_intro(relation,logic_from_truth(boolean.True,proof_equation(shaped)));
  Symbol uq=unique(g,false),w=fol_witness(uq,false),left=p0(w),right=p1(w);
  Symbol members=and(set_in(left,g),set_in(right,g)),key=eq_value(p0(left),p0(right));
  guard=and(members,key);
  Theorem l=logic_rewrite(logic_extract(guard,set_in(left,g)),set_image_membership(left,a,map));
  Theorem r=logic_rewrite(logic_extract(guard,set_in(right,g)),set_image_membership(right,a,map));
  x=fol_witness(get_thm(l)->y,true); Symbol y=fol_witness(get_thm(r)->y,true);
  l=logic_and_right(fol_exists_eliminate(l)); r=logic_and_right(fol_exists_eliminate(r));
  Symbol fx=get_thm(fol_value(x,body))->f,fy=get_thm(fol_value(y,body))->f;
  l=logic_rewrite(l,fol_equal(get_thm(l)->y,eq_value(left,pair(x,fx))));
  r=logic_rewrite(r,fol_equal(get_thm(r)->y,eq_value(right,pair(y,fy))));
  Theorem lx=logic_eq_argument(boolean.P0,l,left,false),ry=logic_eq_argument(boolean.P0,r,right,false);
  lx=logic_rewrite(lx,fol_equal(get_thm(lx)->y,eq_value(p0(left),x)));
  ry=logic_rewrite(ry,fol_equal(get_thm(ry)->y,eq_value(p0(right),y)));
  Theorem xy=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(lx),logic_extract(guard,key)),ry);
  Theorem same=fol_object_congruence(xy,body);
  Theorem lv=logic_eq_argument(boolean.P1,l,left,false),rv=logic_eq_argument(boolean.P1,r,right,false);
  lv=logic_rewrite(lv,fol_equal(get_thm(lv)->y,eq_value(p1(left),fx)));
  rv=logic_rewrite(rv,fol_equal(get_thm(rv)->y,eq_value(p1(right),fy)));
  Theorem equal=logic_eq_transitive(logic_eq_transitive(lv,same),logic_eq_symmetry(rv));
  Theorem uniq=fol_all_intro(uq,logic_from_truth(boolean.True,proof_equation(logic_curry(equal))));
  return theory_scratch_return(mark,logic_close(bool_implications_conjoin(rel,uniq)));
}
Theorem fun_image_function(Symbol domain,Symbol body) {
  static const ProofRecipe recipe={.name="image of a graph map is functional.v1",.arity=2,.equation=true,.derive_many=image_function_derive};
  const Symbol args[]={domain,body}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem image_value_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0],body=v[1],x=v[2],guard=set_in(x,a),map=pair(context.Bvar0,body),g=set_image(a,map);
  Symbol value=get_thm(fol_value(x,body))->f,edge=pair(x,value);
  Theorem law=set_image_membership(edge,a,map);
  Theorem in_g=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_assume(guard),refl(guard,edge)));
  in_g=logic_rewrite_reverse(in_g,law);
  Theorem function=logic_from_truth(guard,fun_image_function(a,body));
  Theorem result=bool_implication_transitive(bool_implications_conjoin(function,in_g),fun_apply_value(g,x,value));
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_refl(fun_apply(g,x)),proof_symm(fol_value(x,body))));
  return theory_scratch_return(mark,result);
}
Theorem fun_image_value(Symbol domain,Symbol body,Symbol x) {
  static const ProofRecipe recipe={.name="image of graph map application.v1",.arity=3,.derive_many=image_value_derive};
  const Symbol args[]={domain,body,x}; return proof_recipe_apply_many(&recipe,args);
}
