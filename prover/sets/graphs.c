#include "prover/sets/graphs.h"
#include "prover/sets/context.h"
#include "prover/sets/algebra.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"

/* Recipe reuse may retain a named function view while this proof inspects
 * its relation/uniqueness fields. Convert only the consumer premise. */
static Theorem graph_compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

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

Theorem fun_union_projection(Symbol f,Symbol g,bool second) {
  return set_image_union(f,g,unary(second?boolean.P1:boolean.P0,context.Bvar0));
}

/* Two same-key edges in a disjoint union must come from the same graph.
 * The four branches reuse the individual uniqueness laws, never enumerate
 * vertices, and leave all graph and domain expressions folded. */
static Theorem disjoint_union_function_derive(const Symbol *v) {
  Symbol f=v[0],g=v[1],u=set_union2(f,g),d=set_disjoint(fun_domain(f),fun_domain(g));
  Symbol guard=and(and(fun_function(f),fun_function(g)),d),rel=fun_relation(u);
  Symbol e=fol_witness(rel,false),h=and(guard,set_in(e,u)),graphs[]={f,g};
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol k=and(h,set_in(e,graphs[i]));
    branches[i]=logic_apply(fol_all_eliminate(logic_and_left(logic_extract(k,fun_function(graphs[i]))),e),logic_and_right(logic_assume(k)));
  }
  Theorem cases=logic_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(e,f,g));
  Theorem relation=fol_all_intro(rel,logic_curry(logic_or_cases(cases,branches[0],branches[1])));
  Symbol uniq=unique(u,false),w=fol_witness(uniq,false),a=p0(w),b=p1(w);
  Symbol key=eq_value(p0(a),p0(b));h=and(and(guard,and(set_in(a,u),set_in(b,u))),key);
  for(unsigned i=0;i<2;++i){
    Symbol k=and(h,set_in(a,graphs[i]));Theorem inner[2];
    for(unsigned j=0;j<2;++j){
      Symbol l=and(k,set_in(b,graphs[j]));
      Theorem am=logic_extract(l,set_in(a,graphs[i])),bm=logic_and_right(logic_assume(l));
      if(i==j){
        Theorem law=fol_all_eliminate(logic_and_right(logic_extract(l,fun_function(graphs[i]))),w);
        inner[j]=logic_apply(logic_apply(law,bool_implications_conjoin(am,bm)),logic_extract(l,key));
      }else{
        Theorem ad=fun_projection_member(graphs[i],a,false,am),bd=fun_projection_member(graphs[j],b,false,bm);
        ad=logic_eq_rewrite(ad,logic_eq_argument(sets.In,logic_extract(l,key),fun_domain(graphs[i]),false));
        Theorem disjoint=logic_extract(l,d);
        if(i)disjoint=logic_rewrite(disjoint,set_disjoint_symmetric(fun_domain(f),fun_domain(g)));
        Theorem absent=set_disjoint_member(fun_domain(graphs[i]),fun_domain(graphs[j]),p0(b),disjoint,ad);
        inner[j]=logic_contradiction(bd,absent,eq_value(p1(a),p1(b)));
      }
    }
    cases=logic_rewrite(logic_extract(k,set_in(b,u)),set_union2_membership(b,f,g));
    branches[i]=logic_or_cases(cases,inner[0],inner[1]);
  }
  cases=logic_rewrite(logic_extract(h,set_in(a,u)),set_union2_membership(a,f,g));
  Theorem uniqueness=fol_all_intro(uniq,logic_curry(logic_curry(logic_or_cases(cases,branches[0],branches[1]))));
  return bool_implications_conjoin(relation,uniqueness);
}
Theorem fun_disjoint_union_function(Symbol f,Symbol g) {
  static const ProofRecipe r={.library=true,.name="disjoint union of functions.v1",.arity=2,.derive_many=disjoint_union_function_derive};
  Symbol v[]={f,g};return proof_recipe_apply_many(&r,v);
}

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

static Theorem product_projection_bounds_derive(const Symbol *v){
  Symbol graph=v[0],a=v[1],b=v[2],product=term(sets.CartProd,a,b),premise=set_subset(graph,product);
  Theorem results[2];
  for(unsigned second=0;second<2;++second){
    Symbol image=second?fun_image(graph):fun_domain(graph),target=second?b:a,
      x=set_subset_witness(image,target),g=and(premise,set_in(x,image)),edge;
    Theorem witness=fun_projection_witness(graph,x,second,logic_and_right(logic_assume(g)),&edge);
    Theorem inside=logic_apply(graph_compose(logic_extract(g,premise),set_subset_eliminate(edge,graph,product)),logic_and_left(witness));
    Theorem parts=logic_and_right(logic_rewrite(inside,set_product_membership(edge,a,b)));
    Theorem member=second?logic_and_right(parts):logic_and_left(parts);
    member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(witness)),target,false));
    results[second]=set_subset_intro(image,target,logic_curry(member));
  }
  return bool_implications_conjoin(results[0],results[1]);
}
Theorem fun_product_projection_bounds(Symbol graph,Symbol a,Symbol b){
  static const ProofRecipe r={.library=true,.name="product bounds both relation projections.v1",.arity=3,.derive_many=product_projection_bounds_derive};
  Symbol v[]={graph,a,b};return proof_recipe_apply_many(&r,v);
}
static Theorem product_bound_derive(const Symbol *v) {
  Symbol graph=v[0],a=v[1],b=v[2],product=term(sets.CartProd,a,b);
  Symbol premise=and(fun_relation(graph),and(set_subset(fun_domain(graph),a),set_subset(fun_image(graph),b)));
  Symbol e=set_subset_witness(graph,product),guard=and(premise,set_in(e,graph));
  Theorem member=logic_and_right(logic_assume(guard));
  Theorem shaped=logic_apply(fol_all_eliminate(logic_extract(guard,fun_relation(graph)),e),member);
  Theorem left=fun_projection_member(graph,e,false,member),right=fun_projection_member(graph,e,true,member);
  left=logic_apply(graph_compose(logic_extract(guard,set_subset(fun_domain(graph),a)),set_subset_eliminate(p0(e),fun_domain(graph),a)),left);
  right=logic_apply(graph_compose(logic_extract(guard,set_subset(fun_image(graph),b)),set_subset_eliminate(p1(e),fun_image(graph),b)),right);
  Theorem inside=bool_implications_conjoin(shaped,bool_implications_conjoin(left,right));
  inside=logic_rewrite_reverse(inside,set_product_membership(e,a,b));
  return set_subset_intro(graph,product,logic_curry(inside));
}
Theorem fun_product_bound(Symbol graph,Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="relation bounded by projection product.v1",.arity=3,.derive_many=product_bound_derive};
  Symbol v[]={graph,a,b};return proof_recipe_apply_many(&r,v);
}
static Theorem empty_properties_derive(const Symbol*v){
  (void)v;Symbol z=boolean.False,s=set_singleton(pair(z,z));
  Theorem single=logic_and_left(logic_from_truth(boolean.True,proof_equation(fun_singleton_properties(z,z))));
  Theorem sub=logic_from_truth(boolean.True,proof_equation(set_empty_subset(s)));
  Theorem inj=graph_compose(bool_implications_conjoin(sub,single),fun_subset_injective(z,s));
  Theorem dom=proof_equation(eq_introduce(set_image_empty(unary(boolean.P0,context.Bvar0))));
  Theorem im=proof_equation(eq_introduce(set_image_empty(unary(boolean.P1,context.Bvar0))));
  dom=logic_from_truth(boolean.True,dom);im=logic_from_truth(boolean.True,im);
  return logic_close(bool_implications_conjoin(inj,bool_implications_conjoin(dom,im)));
}
Theorem fun_empty_properties(void){
  static const ProofRecipe r={.library=true,.name="empty function properties.v1",.arity=1,.derive_many=empty_properties_derive};
  return proof_recipe_apply_many(&r,(Symbol[]){X});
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
  const Symbol args[]={graph,x};
  ScratchMark mark=theory_scratch_mark();
  Theorem result=proof_recipe_apply_many(&recipe,args);
  ThmBody guard=*get_thm(theory_node(get_thm(result)->x).definition);
  ThmBody member=*get_thm(theory_node(guard.y).definition);
  theory_require(guard.f==boolean.And&&member.f==sets.In,"graph edge premise shape");
  Symbol domain=fun_domain(graph);
  if(member.y!=domain){
    /* A cached recipe may preserve a named domain supplied by its first
     * caller. Return the projection image used by the graph interface. */
    ThmBody call=*get_thm(theory_node(member.y).definition);
    Theorem projection=call.f==sets.Image?proof_refl(member.y):proof_equation(set_definition(call.f,call.x,call.y));
    projection=proof_trans(projection,fol_equal(get_thm(projection)->f,domain));
    Theorem test=proof_congruence(sets.In,proof_refl(member.x),projection);
    result=logic_change_guard(result,proof_congruence(boolean.And,proof_refl(guard.x),test));
  }
  return theory_scratch_return(mark,result);
}
static Theorem apply_range_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],value=fun_apply(g,x),edge=pair(x,value);
  Theorem member=fun_projection_member(g,edge,true,fun_apply_edge(g,x));
  member=logic_rewrite(member,fol_equal(get_thm(member)->y,set_in(value,fun_image(g))));
  return theory_scratch_return(mark,member);
}
Theorem fun_apply_range(Symbol graph,Symbol x) {
  static const ProofRecipe recipe={.library=true,.name="graph application in image.v1",.arity=2,.derive_many=apply_range_derive};
  const Symbol args[]={graph,x};
  /* Named view registration can happen after the shared recipe was built.
   * Return the public raw image view independently of that preparation order. */
  Theorem t=proof_recipe_apply_many(&recipe,args);Symbol wanted=set_in(fun_apply(graph,x),fun_image(graph));
  if(get_thm(t)->y==wanted)return t;
  ThmBody membership=*get_thm(theory_node(get_thm(t)->y).definition);
  Symbol image=membership.y;Theorem definition=theory_node(image).definition;
  FolFold views[2];fol_unfold_begin(views,image);
  if(definition)fol_unfold_begin(views+1,get_thm(definition)->f);
  t=fol_align_conclusion(t,wanted);
  if(definition)fol_fold_end(views+1);
  fol_fold_end(views);return t;
}
static Theorem apply_value_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],edge=pair(x,y),guard=and(fun_function(g),set_in(edge,g));
  Theorem function=logic_extract(guard,fun_function(g)), member=logic_extract(guard,set_in(edge,g));
  Theorem domain=fun_projection_member(g,edge,false,member);
  Theorem chosen=graph_compose(bool_implications_conjoin(function,domain),fun_apply_edge(g,x));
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
  Theorem value=graph_compose(bool_implications_conjoin(function,canonical),fun_apply_value(g,p0(e),p1(e)));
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
  Theorem in_h=logic_apply(graph_compose(logic_extract(local,set_subset(g,h)),set_subset_eliminate(e,g,h)),logic_extract(local,set_in(e,g)));
  Theorem shaped=logic_apply(fol_all_eliminate(logic_and_left(logic_extract(local,fun_function(h))),e),in_h);
  Theorem relates=fol_all_intro(relation,logic_curry(shaped));
  Symbol uniqueness=unique(g,false),both=fol_witness(uniqueness,false),p=p0(both),q=p1(both);
  Symbol members=and(set_in(p,g),set_in(q,g)),key=eq_value(p0(p),p0(q));
  local=and(and(guard,members),key);
  Theorem in_p=logic_apply(graph_compose(logic_extract(local,set_subset(g,h)),set_subset_eliminate(p,g,h)),logic_extract(local,set_in(p,g)));
  Theorem in_q=logic_apply(graph_compose(logic_extract(local,set_subset(g,h)),set_subset_eliminate(q,g,h)),logic_extract(local,set_in(q,g)));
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
  Theorem result=graph_compose(bool_implications_conjoin(subset,logic_assume(guard)),fun_subset_function(fun_restrict(g,a),g));
  return theory_scratch_return(mark,result);
}
Theorem fun_restrict_function(Symbol graph,Symbol domain) {
  static const ProofRecipe recipe={.name="restriction is function.v1",.arity=2,.derive_many=restrict_function_derive};
  const Symbol args[]={graph,domain}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_domain_exact_derive(const Symbol *v) {
  Symbol g=v[0],a=v[1],r=fun_restrict(g,a),d=fun_domain(r),guard=set_subset(a,fun_domain(g));
  Symbol x=set_subset_witness(d,a),local=and(guard,set_in(x,d));
  Theorem pieces=logic_rewrite(logic_extract(local,set_in(x,d)),fun_restrict_domain_membership(g,a,x));
  Theorem forward=set_subset_intro(d,a,logic_curry(logic_and_right(pieces)));
  x=set_subset_witness(a,d);local=and(guard,set_in(x,a));
  Theorem member=logic_extract(local,set_in(x,a));
  Theorem in_g=logic_apply(graph_compose(logic_extract(local,guard),set_subset_eliminate(x,a,fun_domain(g))),member);
  pieces=logic_rewrite_reverse(bool_implications_conjoin(in_g,member),fun_restrict_domain_membership(g,a,x));
  Theorem backward=set_subset_intro(a,d,logic_curry(pieces));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(d,a));
}
Theorem fun_restrict_domain_exact(Symbol g,Symbol a) {
  static const ProofRecipe r={.name="restriction exact domain.v1",.arity=2,.derive_many=restrict_domain_exact_derive};
  Symbol v[]={g,a};return proof_recipe_apply_many(&r,v);
}
static Theorem restrict_domain_intersection_member(Symbol x,void *data) {
  const Symbol *v=data;
  Theorem domain=fun_restrict_domain_membership(v[0],v[1],x);
  Theorem meet=set_intersection_membership(x,fun_domain(v[0]),v[1]);
  return proof_trans(domain,proof_symm(meet));
}
static Theorem restrict_domain_intersection_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1]};
  return set_equal_membership(fun_domain(fun_restrict(v[0],v[1])),
    set_intersect2(fun_domain(v[0]),v[1]),restrict_domain_intersection_member,args);
}
Theorem fun_restrict_domain_intersection(Symbol g,Symbol a) {
  static const ProofRecipe r={.library=true,.name="restriction domain intersection.v1",
    .arity=2,.equation=true,.derive_many=restrict_domain_intersection_derive};
  Symbol v[]={g,a};return proof_recipe_apply_many(&r,v);
}
static Theorem restrict_value_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],a=v[1],x=v[2],guard=and(fun_function(g),and(set_in(x,fun_domain(g)),set_in(x,a)));
  Theorem function=logic_extract(guard,fun_function(g));
  Theorem edge=graph_compose(bool_implications_conjoin(function,logic_extract(guard,set_in(x,fun_domain(g)))),fun_apply_edge(g,x));
  Symbol value=fun_apply(g,x),r=fun_restrict(g,a);
  edge=logic_rewrite_reverse(bool_implications_conjoin(edge,logic_extract(guard,set_in(x,a))),fun_restrict_membership(g,a,pair(x,value)));
  Theorem restricted=graph_compose(function,fun_restrict_function(g,a));
  return theory_scratch_return(mark,graph_compose(bool_implications_conjoin(restricted,edge),fun_apply_value(r,x,value)));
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
    Theorem domain=logic_apply(graph_compose(logic_extract(local,set_subset(a,fun_domain(target))),
      set_subset_eliminate(x,a,fun_domain(target))),in_a);
    Theorem edge=graph_compose(bool_implications_conjoin(logic_extract(local,fun_function(target)),domain),fun_apply_edge(target,x));
    Theorem equal=fol_all_eliminate(logic_extract(local,agreement),x);
    Symbol wanted=implies(set_in(x,a),eq_value(fun_apply(g,x),fun_apply(h,x)));
    equal=logic_rewrite(equal,fol_equal(get_thm(equal)->y,wanted));
    equal=logic_apply(equal,in_a);
    if (i) equal=logic_eq_symmetry(equal);
    Theorem description=graph_compose(bool_implications_conjoin(logic_extract(local,fun_function(source)),in_source),fun_edge_description(source,e));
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
      Theorem in_b=logic_apply(graph_compose(logic_extract(local,guard),set_subset_eliminate(p0(e),a,b)),in_a);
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
  Theorem gf=graph_compose(bool_implications_conjoin(inclusion,hf),fun_subset_function(g,h));
  Theorem edge=graph_compose(bool_implications_conjoin(gf,logic_extract(guard,set_in(x,fun_domain(g)))),fun_apply_edge(g,x));
  Symbol value=fun_apply(g,x),e=pair(x,value);
  edge=logic_apply(graph_compose(inclusion,set_subset_eliminate(e,g,h)),edge);
  Theorem result=graph_compose(bool_implications_conjoin(hf,edge),fun_apply_value(h,x,value));
  return theory_scratch_return(mark,logic_eq_symmetry(result));
}
Theorem fun_subset_value(Symbol g,Symbol h,Symbol x) {
  static const ProofRecipe recipe={.library=true,.name="subgraph application.v1",.arity=3,.derive_many=subset_value_derive};
  const Symbol args[]={g,h,x}; return proof_recipe_apply_many(&recipe,args);
}
static Theorem restrict_subgraph_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],h=v[1],a=v[2],guard=and(fun_function(h),and(set_subset(g,h),set_subset(a,fun_domain(g))));
  Theorem hf=logic_extract(guard,fun_function(h)),inclusion=logic_extract(guard,set_subset(g,h));
  Theorem gf=graph_compose(bool_implications_conjoin(inclusion,hf),fun_subset_function(g,h));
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
    if (!i) member=logic_apply(graph_compose(logic_weaken(local,inclusion),set_subset_eliminate(e,g,h)),member);
    else {
      Theorem domain=logic_apply(graph_compose(logic_extract(local,set_subset(a,fun_domain(g))),set_subset_eliminate(x,a,fun_domain(g))),in_a);
      Theorem edge=graph_compose(bool_implications_conjoin(logic_weaken(local,gf),domain),fun_apply_edge(g,x));
      Theorem values=graph_compose(bool_implications_conjoin(logic_weaken(local,hf),bool_implications_conjoin(logic_weaken(local,inclusion),domain)),fun_subset_value(g,h,x));
      Theorem description=graph_compose(bool_implications_conjoin(logic_weaken(local,hf),member),fun_edge_description(h,e));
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
  Theorem value=graph_compose(bool_implications_conjoin(logic_weaken(local,function),canonical),fun_apply_value(g,x,p1(e)));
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
static Theorem insert_projection_derive(const Symbol *v,bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],x=v[1],y=v[2],z=v[3],h=fun_insert(g,x,y),edge=pair(x,y);
  Symbol coordinate=second?y:x,projection=second?boolean.P1:boolean.P0;
  Symbol left=set_in(z,(second?fun_image(h):fun_domain(h))),right=term(boolean.Or,set_in(z,(second?fun_image(g):fun_domain(g))),eq_value(z,coordinate)),e;
  Theorem parts=fun_projection_witness(h,z,second,logic_assume(left),&e);
  Theorem cases=logic_rewrite(logic_and_left(parts),fun_insert_membership(g,x,y,e));
  Symbol old=and(left,set_in(e,g)),fresh=and(left,eq_value(e,edge));
  Theorem a=fun_projection_intro(g,z,e,second,logic_extract(old,set_in(e,g)),logic_weaken(old,logic_and_right(parts)));
  a=logic_or_intro(a,eq_value(z,coordinate),false);
  Theorem key=logic_eq_argument(projection,logic_extract(fresh,eq_value(e,edge)),e,false);
  key=logic_rewrite(key,fol_equal(get_thm(key)->y,eq_value(unary(projection,e),coordinate)));
  Theorem b=logic_eq_transitive(logic_weaken(fresh,logic_and_right(parts)),key);
  b=logic_or_intro(b,set_in(z,(second?fun_image(g):fun_domain(g))),true);
  Theorem forward=logic_or_cases(cases,a,b);
  old=and(right,set_in(z,(second?fun_image(g):fun_domain(g)))); fresh=and(right,eq_value(z,coordinate));
  a=logic_apply(logic_from_truth(old,proof_equation(set_image_monotone(g,h,unary(projection,context.Bvar0)))),logic_from_truth(old,fun_insert_subset(g,x,y)));
  a=logic_apply(graph_compose(a,set_subset_eliminate(z,(second?fun_image(g):fun_domain(g)),(second?fun_image(h):fun_domain(h)))),logic_extract(old,set_in(z,(second?fun_image(g):fun_domain(g)))));
  Theorem in_h=logic_rewrite_reverse(logic_or_intro(refl(fresh,edge),set_in(edge,g),true),fun_insert_membership(g,x,y,edge));
  b=fun_projection_member(h,edge,second,in_h);
  b=logic_eq_rewrite(b,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(fresh,eq_value(z,coordinate))),(second?fun_image(h):fun_domain(h)),false));
  Theorem backward=logic_or_cases(logic_assume(right),a,b);
  return theory_scratch_return(mark,bool_implies_antisymm(forward,backward));
}
static Theorem insert_domain_derive(const Symbol *v) { return insert_projection_derive(v,false); }
static Theorem insert_range_derive(const Symbol *v) { return insert_projection_derive(v,true); }
Theorem fun_insert_domain(Symbol g,Symbol x,Symbol y,Symbol z) {
  static const ProofRecipe recipe={.name="graph insertion domain.v1",.arity=4,.equation=true,.derive_many=insert_domain_derive};
  const Symbol args[]={g,x,y,z}; return proof_recipe_apply_many(&recipe,args);
}
Theorem fun_insert_range(Symbol g,Symbol x,Symbol y,Symbol z) {
  static const ProofRecipe recipe={.name="graph insertion range.v1",.arity=4,.equation=true,.derive_many=insert_range_derive};
  const Symbol args[]={g,x,y,z}; return proof_recipe_apply_many(&recipe,args);
}
typedef struct { Symbol g,x,y;bool second; } InsertProjection;
static Theorem insert_projection_member(Symbol z,void *data) {
  InsertProjection *d=data;Symbol base=d->second?fun_image(d->g):fun_domain(d->g),value=d->second?d->y:d->x;
  Theorem left=d->second?fun_insert_range(d->g,d->x,d->y,z):fun_insert_domain(d->g,d->x,d->y,z);
  Theorem right=proof_trans(set_union2_membership(z,base,set_singleton(value)),
    proof_congruence(boolean.Or,proof_refl(set_in(z,base)),set_singleton_membership(z,value)));
  return proof_trans(left,proof_symm(right));
}
static Theorem insert_projections_derive(const Symbol *v) {
  Symbol g=v[0],x=v[1],y=v[2],h=fun_insert(g,x,y);InsertProjection data={g,x,y,false};
  Theorem domain=set_equal_membership(fun_domain(h),set_union2(fun_domain(g),set_singleton(x)),insert_projection_member,&data);
  data.second=true;
  Theorem image=set_equal_membership(fun_image(h),set_union2(fun_image(g),set_singleton(y)),insert_projection_member,&data);
  return logic_close(bool_implications_conjoin(
    logic_from_truth(boolean.True,proof_equation(eq_introduce(domain))),
    logic_from_truth(boolean.True,proof_equation(eq_introduce(image)))));
}
Theorem fun_insert_projections(Symbol g,Symbol x,Symbol y) {
  static const ProofRecipe r={.library=true,.name="graph insertion projections.v1",.arity=3,.equation=true,.derive_many=insert_projections_derive};
  Symbol v[]={g,x,y};return proof_recipe_apply_many(&r,v);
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
  Theorem description=graph_compose(bool_implications_conjoin(logic_extract(local,fun_function(g)),logic_and_left(member)),fun_edge_description(g,e));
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
  Theorem domain=logic_apply(graph_compose(logic_extract(local,set_subset(a,fun_domain(g))),set_subset_eliminate(x,a,fun_domain(g))),in_a);
  Theorem in_g=graph_compose(bool_implications_conjoin(logic_extract(local,fun_function(g)),domain),fun_apply_edge(g,x));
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
  Theorem application=fun_apply_value(g,x,value);
  Theorem premise=bool_implications_conjoin(function,in_g);
  premise=logic_rewrite(premise,fol_equal(get_thm(premise)->y,get_thm(application)->x));
  Theorem result=graph_compose(premise,application);
  result=logic_rewrite(result,proof_congruence(equality_axioms.Eq,proof_refl(fun_apply(g,x)),proof_symm(fol_value(x,body))));
  return theory_scratch_return(mark,result);
}
Theorem fun_image_value(Symbol domain,Symbol body,Symbol x) {
  static const ProofRecipe recipe={.name="image of graph map application.v1",.arity=3,.derive_many=image_value_derive};
  const Symbol args[]={domain,body,x}; return proof_recipe_apply_many(&recipe,args);
}

/* Inverse graphs and injectivity, shared with Cantor--Bernstein. */
static Symbol swap(Symbol a) { return pair(p1(a),p0(a)); }
Symbol fun_inverse(Symbol graph) { return set_image(graph,swap(context.Bvar0)); }
Symbol fun_injective(Symbol graph) { return and(fun_function(graph),fun_function(fun_inverse(graph))); }
Symbol fun_injective_conditions(Symbol graph) {
  return and(fun_relation(graph),and(unique(graph,false),unique(graph,true)));
}
/* Inversion is an image, hence monotone even for sets which are not
 * relations. Subsets inherit both functionality conditions of a bijection. */
Theorem fun_inverse_subset(Symbol g,Symbol h) {
  return set_image_monotone(g,h,swap(context.Bvar0));
}
static Theorem subset_injective_derive(const Symbol *v) {
  Symbol g=v[0],h=v[1],guard=and(set_subset(g,h),fun_injective(h));
  Theorem subset=logic_extract(guard,set_subset(g,h));
  Theorem injection=logic_extract(guard,fun_injective(h));
  Theorem forward=graph_compose(
    bool_implications_conjoin(subset,logic_and_left(injection)),fun_subset_function(g,h));
  Theorem inverse=graph_compose(subset,fun_inverse_subset(g,h));
  Theorem backward=graph_compose(
    bool_implications_conjoin(inverse,logic_and_right(injection)),
    fun_subset_function(fun_inverse(g),fun_inverse(h)));
  return bool_implications_conjoin(forward,backward);
}
Theorem fun_subset_injective(Symbol g,Symbol h) {
  static const ProofRecipe recipe={.name="subgraph is injective.v1",.arity=2,.derive_many=subset_injective_derive};
  const Symbol v[]={g,h};return proof_recipe_apply_many(&recipe,v);
}
static Theorem restrict_injective_derive(const Symbol *v) {
  Symbol g=v[0],a=v[1],guard=fun_injective(g);
  Theorem subset=logic_from_truth(guard,set_select_subset(g,set_in(p0(context.Bvar0),ctx_lift(a))));
  return graph_compose(bool_implications_conjoin(subset,logic_assume(guard)),
    fun_subset_injective(fun_restrict(g,a),g));
}
Theorem fun_restrict_injective(Symbol g,Symbol a) {
  static const ProofRecipe recipe={.name="restriction is injective.v1",.arity=2,.derive_many=restrict_injective_derive};
  const Symbol v[]={g,a};return proof_recipe_apply_many(&recipe,v);
}
static Theorem swapped_member(Symbol graph, Symbol e, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Theorem law=set_image_membership(swap(e),graph,swap(context.Bvar0));
  Theorem parts=bool_implications_conjoin(member,refl(get_thm(member)->x,swap(e)));
  Theorem result=fol_exists_intro(get_thm(law)->f,e,parts);
  return theory_scratch_return(mark,logic_rewrite_reverse(result,law));
}
static Theorem inverse_value_derive(Symbol g,Symbol x,Symbol unused){
  (void)unused;Symbol guard=and(fun_injective(g),set_in(x,fun_domain(g))),v=fun_apply(g,x);
  Theorem inj=logic_and_left(logic_assume(guard));
  Theorem edge=graph_compose(bool_implications_conjoin(logic_and_left(inj),logic_and_right(logic_assume(guard))),fun_apply_edge(g,x));
  edge=swapped_member(g,pair(x,v),edge);
  edge=fol_align_conclusion(edge,set_in(pair(v,x),fun_inverse(g)));
  return graph_compose(bool_implications_conjoin(logic_and_right(inj),edge),fun_apply_value(fun_inverse(g),v,x));
}
Theorem fun_inverse_value(Symbol g,Symbol x){
  static const ProofRecipe recipe={.library=true,.name="injective inverse evaluation.v1",.arity=2,.derive=inverse_value_derive};
  return proof_recipe_apply(&recipe,g,x,x);
}
static Theorem swapped_witness(Symbol graph, Symbol e, Theorem member, Symbol *w) {
  ScratchMark mark=theory_scratch_mark();
  Theorem exists=logic_rewrite(member,set_image_membership(e,graph,swap(context.Bvar0)));
  *w=fol_witness(get_thm(exists)->y,true);
  return theory_scratch_return(mark,fol_exists_eliminate(exists));
}
static Theorem apply_unique(Theorem all, Symbol e, Symbol d, Theorem first, Theorem second, Theorem key) {
  ScratchMark mark=theory_scratch_mark();
  Theorem law=fol_all_eliminate(all,pair(e,d));
  law=logic_apply(law,bool_implications_conjoin(first,second));
  return theory_scratch_return(mark,logic_apply(law,key));
}

PROFILE_PROOF(fun_inverse_relation, (Symbol graph), (graph)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol inverse=fun_inverse(graph), goal=fun_relation(inverse), e=fol_witness(goal,false);
  Symbol guard=and(boolean.True,set_in(e,inverse)), w;
  Theorem parts=swapped_witness(graph,e,logic_extract(guard,set_in(e,inverse)),&w);
  ConditionalEquation equality=conditional_equation(logic_and_right(parts));
  ConditionalEquation first=conditional_congruence(boolean.P0,equality,equality);
  ConditionalEquation second=conditional_congruence(boolean.P1,equality,equality);
  ConditionalEquation coords=conditional_symmetry(conditional_congruence(boolean.Pair,first,second));
  ConditionalEquation shaped=conditional_transitive(equality,coords);
  Theorem result=fol_all_intro(goal,logic_curry(conditional_predicate(shaped)));
  return theory_scratch_return(mark,logic_close(result));
}

/* Swapping interchanges the two uniqueness conditions. This holds for any
 * set: it does not need pair eta or even assume the original is a relation. */
static Theorem inverse_unique(Symbol graph) {
  ScratchMark mark=theory_scratch_mark();
  Symbol inverse=fun_inverse(graph), original=unique(graph,true), reversed=unique(inverse,false);
  Theorem directions[2];
  for (unsigned i=0;i<2;++i) {
    Symbol source=i ? original : reversed, goal=i ? reversed : original;
    Symbol set=i ? inverse : graph, zpair=fol_witness(goal,false);
    Symbol e=p0(zpair), d=p1(zpair);
    Symbol key=eq_value(i ? p0(e) : p1(e),i ? p0(d) : p1(d));
    Symbol guard=and(and(source,and(set_in(e,set),set_in(d,set))),key);
    Theorem first=logic_extract(guard,set_in(e,set)), second=logic_extract(guard,set_in(d,set));
    Theorem result;
    if (!i) {
      first=swapped_member(graph,e,first);
      second=swapped_member(graph,d,second);
      result=apply_unique(logic_extract(guard,source),swap(e),swap(d),first,second,logic_extract(guard,key));
    } else {
      Symbol w,z;
      first=swapped_witness(graph,e,first,&w);
      second=swapped_witness(graph,d,second,&z);
      ConditionalEquation ew=conditional_equation(logic_and_right(first)), dz=conditional_equation(logic_and_right(second));
      if (conditional_equations_are_ite()) {
        /* Transport the whole uniqueness implication from witness coordinates
         * to edge coordinates. Neither coordinate equality is exported and
         * the conclusion is never re-imported as a rewriting premise. */
        ConditionalEquation keys=conditional_congruence(equality_axioms.Eq,
          conditional_congruence(boolean.P0,ew,ew),conditional_congruence(boolean.P0,dz,dz));
        ConditionalEquation values=conditional_congruence(equality_axioms.Eq,
          conditional_congruence(boolean.P1,ew,ew),conditional_congruence(boolean.P1,dz,dz));
        ConditionalEquation implication=conditional_congruence(boolean.Impl,keys,values);
        Theorem law=fol_all_eliminate(logic_extract(guard,source),pair(w,z));
        law=logic_apply(law,bool_implications_conjoin(logic_and_left(first),logic_and_left(second)));
        result=conditional_truth(law,conditional_symmetry(implication));
        result=logic_apply(result,logic_extract(guard,key));
      } else {
        ConditionalEquation ew1=conditional_congruence(boolean.P0,ew,ew), dz1=conditional_congruence(boolean.P0,dz,dz);
        ConditionalEquation same=conditional_transitive(conditional_symmetry(ew1),conditional_equation(logic_extract(guard,key)));
        same=conditional_transitive(same,dz1);
        result=apply_unique(logic_extract(guard,source),w,z,logic_and_left(first),logic_and_left(second),conditional_predicate(same));
        ConditionalEquation ew2=conditional_congruence(boolean.P1,ew,ew), dz2=conditional_congruence(boolean.P1,dz,dz);
        ConditionalEquation final=conditional_transitive(ew2,conditional_equation(result));
        final=conditional_transitive(final,conditional_symmetry(dz2));
        result=conditional_predicate(final);
      }
    }
    directions[i]=fol_all_intro(goal,logic_curry(logic_curry(result)));
  }
  return theory_scratch_return(mark,bool_implies_antisymm(directions[0],directions[1]));
}

static Theorem fun_injective_criteria_derive(Symbol graph) {
  ScratchMark mark=theory_scratch_mark();
  /* The inverse relation is true and its uniqueness is already an exact
   * equation: rewrite the conjunction and reassociate it directly. */
  Symbol relation=fun_relation(graph), first=unique(graph,false), second=unique(graph,true);
  Theorem equivalence=inverse_unique(graph);
  Theorem inverse=proof_congruence(boolean.And,proof_symm(fun_inverse_relation(graph)),equivalence);
  inverse=proof_trans(inverse,proof_equation(proof_instantiate(boolean.commutative,boolean.True,second)));
  inverse=proof_trans(inverse,proof_equation_symm(proof_instantiate(boolean.identity,second,Y)));
  Theorem result=proof_congruence(boolean.And,proof_refl(fun_function(graph)),inverse);
  return theory_scratch_return(mark,proof_trans(result,
    proof_equation(proof_instantiate3(boolean.associative,relation,first,second))));
}

static Theorem fun_injective_criteria_recipe(const Symbol *v) {
  return fun_injective_criteria_derive(v[0]);
}
PROFILE_PROOF(fun_injective_criteria, (Symbol graph), (graph)) {
  static const ProofRecipe recipe={.name="schema fun_injective_criteria",.arity=1,
    .equation=true,.derive_many=fun_injective_criteria_recipe};
  Symbol arguments[]={graph};
  return proof_recipe_apply_many(&recipe,arguments);
}

/* Inverting twice reconstructs a relation, not an arbitrary set: opaque pair
 * only has its two projection laws, so the relation premise is essential. */
static Theorem inverse_insert_derive(const Symbol *v) {
  Symbol g=v[0],x=v[1],y=v[2],h=fun_insert(g,x,y),inv=fun_inverse(g),j=fun_insert(inv,y,x),ih=fun_inverse(h);
  Symbol z=set_subset_witness(ih,j),guard=and(boolean.True,set_in(z,ih)),e;
  Theorem origin=swapped_witness(h,z,logic_extract(guard,set_in(z,ih)),&e);
  Theorem split=logic_rewrite(logic_and_left(origin),fun_insert_membership(g,x,y,e));
  Symbol old=and(guard,set_in(e,g)),fresh=and(guard,eq_value(e,pair(x,y)));
  Theorem member=swapped_member(g,e,logic_extract(old,set_in(e,g)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(old,logic_and_right(origin))),inv,false));
  Theorem left=logic_rewrite_reverse(logic_or_intro(member,eq_value(z,pair(y,x)),false),fun_insert_membership(inv,y,x,z));
  Theorem equal=fol_object_congruence(logic_extract(fresh,eq_value(e,pair(x,y))),swap(context.Bvar0));
  equal=logic_eq_transitive(logic_weaken(fresh,logic_and_right(origin)),equal);
  equal=logic_rewrite(equal,fol_equal(get_thm(equal)->y,eq_value(z,pair(y,x))));
  Theorem right=logic_rewrite_reverse(logic_or_intro(equal,set_in(z,inv),true),fun_insert_membership(inv,y,x,z));
  Theorem first=set_subset_intro(ih,j,logic_curry(logic_or_cases(split,left,right)));
  z=set_subset_witness(j,ih);guard=and(boolean.True,set_in(z,j));
  split=logic_rewrite(logic_extract(guard,set_in(z,j)),fun_insert_membership(inv,y,x,z));
  old=and(guard,set_in(z,inv));fresh=and(guard,eq_value(z,pair(y,x)));
  Theorem subset=graph_compose(logic_from_truth(old,fun_insert_subset(g,x,y)),fun_inverse_subset(g,h));
  left=logic_apply(graph_compose(subset,set_subset_eliminate(z,inv,ih)),logic_extract(old,set_in(z,inv)));
  member=logic_rewrite_reverse(logic_or_intro(refl(fresh,pair(x,y)),set_in(pair(x,y),g),true),fun_insert_membership(g,x,y,pair(x,y)));
  member=swapped_member(h,pair(x,y),member);
  member=logic_rewrite(member,fol_equal(get_thm(member)->y,set_in(pair(y,x),ih)));
  right=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(fresh,eq_value(z,pair(y,x)))),ih,false));
  Theorem second=set_subset_intro(j,ih,logic_curry(logic_or_cases(split,left,right)));
  Theorem result=logic_close(logic_rewrite(bool_implications_conjoin(first,second),set_extensionality(ih,j)));
  return eq_eliminate(proof_as_application(result,equality_axioms.Eq,ih,j));
}
Theorem fun_inverse_insert(Symbol g,Symbol x,Symbol y) {
  static const ProofRecipe r={.name="inverse graph insertion.v1",.arity=3,.equation=true,.derive_many=inverse_insert_derive};
  Symbol v[]={g,x,y};return proof_recipe_apply_many(&r,v);
}
static Theorem fresh_compatible(Symbol g,Symbol x,Symbol y,Theorem absent) {
  Symbol guard=get_thm(absent)->x,member=set_in(x,fun_domain(g)),local=and(guard,member);
  return logic_curry(logic_contradiction(logic_extract(local,member),logic_weaken(local,absent),eq_value(fun_apply(g,x),y)));
}
static Theorem insert_injective_derive(const Symbol *v) {
  Symbol g=v[0],x=v[1],y=v[2],inv=fun_inverse(g),h=fun_insert(g,x,y);
  Symbol nx=unary(boolean.Not,set_in(x,fun_domain(g))),ny=unary(boolean.Not,set_in(y,fun_image(g)));
  Symbol guard=and(fun_injective(g),and(nx,ny));
  Theorem inj=logic_extract(guard,fun_injective(g));
  Theorem forward=graph_compose(bool_implications_conjoin(logic_and_left(inj),fresh_compatible(g,x,y,logic_extract(guard,nx))),fun_insert_function(g,x,y));
  Theorem projections=logic_from_truth(guard,fun_inverse_projections(g));
  Theorem dom=logic_and_left(projections);
  Theorem change=logic_eq_argument(sets.In,logic_eq_symmetry(dom),y,true);
  change=logic_eq_congruence(boolean.Not,change,change);
  Theorem absent=logic_eq_rewrite(logic_extract(guard,ny),change);
  Theorem backward=graph_compose(bool_implications_conjoin(logic_and_right(inj),fresh_compatible(inv,y,x,absent)),fun_insert_function(inv,y,x));
  Theorem same=fun_inverse_insert(g,x,y);
  Theorem substitution=fol_predicate_congruence(logic_from_truth(guard,proof_equation(eq_introduce(same))),fun_function(context.Bvar0));
  substitution=logic_rewrite(substitution,fol_equal(get_thm(substitution)->y,eq_value(fun_function(fun_inverse(h)),fun_function(fun_insert(inv,y,x)))));
  backward=logic_eq_rewrite(backward,logic_eq_symmetry(substitution));
  return bool_implications_conjoin(forward,backward);
}
Theorem fun_insert_injective(Symbol g,Symbol x,Symbol y) {
  static const ProofRecipe r={.name="fresh graph insertion injective.v1",.arity=3,.derive_many=insert_injective_derive};
  Symbol v[]={g,x,y};return proof_recipe_apply_many(&r,v);
}
static Theorem inverse_involution_derive(const Symbol *v) {
  Symbol g=v[0],inv=fun_inverse(g),twice=fun_inverse(inv),guard=fun_relation(g);
  Symbol w=set_subset_witness(twice,g),local=and(guard,set_in(w,twice)),e,d;
  Theorem outer=swapped_witness(inv,w,logic_extract(local,set_in(w,twice)),&e);
  Theorem inner=swapped_witness(g,e,logic_and_left(outer),&d);
  Theorem shaped=logic_apply(fol_all_eliminate(logic_extract(local,guard),d),logic_and_left(inner));
  Theorem swapped=fol_object_congruence(logic_and_right(inner),swap(context.Bvar0));
  Theorem equal=logic_eq_transitive(logic_and_right(outer),swapped);
  equal=logic_eq_transitive(equal,logic_eq_symmetry(shaped));
  Theorem member=logic_eq_rewrite(logic_and_left(inner),logic_eq_argument(sets.In,logic_eq_symmetry(equal),g,false));
  Theorem first=set_subset_intro(twice,g,logic_curry(member));
  w=set_subset_witness(g,twice);local=and(guard,set_in(w,g));
  member=swapped_member(g,w,logic_extract(local,set_in(w,g)));
  member=swapped_member(inv,swap(w),member);
  shaped=logic_apply(fol_all_eliminate(logic_extract(local,guard),w),logic_extract(local,set_in(w,g)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(shaped),twice,false));
  Theorem second=set_subset_intro(g,twice,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(first,second),set_extensionality(twice,g));
}
Theorem fun_inverse_involution(Symbol g) {
  static const ProofRecipe recipe={.name="relation inverse involution.v1",.arity=1,.derive_many=inverse_involution_derive};
  const Symbol v[]={g};return proof_recipe_apply_many(&recipe,v);
}
static Theorem inverse_injective_derive(const Symbol *v) {
  Symbol g=v[0],guard=fun_injective(g),inv=fun_inverse(g);
  Theorem function=logic_and_left(logic_assume(guard));
  Theorem relation=logic_and_left(function);
  Theorem twice=graph_compose(relation,fun_inverse_involution(g));
  Theorem transport=fol_predicate_congruence(logic_eq_symmetry(twice),fun_function(context.Bvar0));
  transport=logic_rewrite(transport,fol_equal(get_thm(transport)->y,eq_value(fun_function(g),fun_function(fun_inverse(inv)))));
  return bool_implications_conjoin(logic_and_right(logic_assume(guard)),logic_eq_rewrite(function,transport));
}
Theorem fun_inverse_injective(Symbol g) {
  static const ProofRecipe recipe={.name="inverse preserves injection.v1",.arity=1,.derive_many=inverse_injective_derive};
  const Symbol v[]={g};return proof_recipe_apply_many(&recipe,v);
}
static Theorem inverse_projection(Symbol g,bool second) {
  Symbol inv=fun_inverse(g),a=second?fun_image(inv):fun_domain(inv),b=second?fun_domain(g):fun_image(g);
  Symbol w=set_subset_witness(a,b),guard=and(boolean.True,set_in(w,a)),e,d;
  Theorem projected=fun_projection_witness(inv,w,second,logic_extract(guard,set_in(w,a)),&e);
  Theorem origin=swapped_witness(g,e,logic_and_left(projected),&d);
  Symbol op=second?boolean.P1:boolean.P0;
  Theorem coordinate=fol_object_congruence(logic_and_right(origin),unary(op,context.Bvar0));
  coordinate=logic_eq_transitive(logic_and_right(projected),coordinate);
  Theorem member=fun_projection_intro(g,w,d,!second,logic_and_left(origin),coordinate);
  Theorem first=set_subset_intro(a,b,logic_curry(member));
  w=set_subset_witness(b,a);guard=and(boolean.True,set_in(w,b));
  projected=fun_projection_witness(g,w,!second,logic_extract(guard,set_in(w,b)),&e);
  member=swapped_member(g,e,logic_and_left(projected));
  member=fun_projection_intro(inv,w,swap(e),second,member,logic_and_right(projected));
  Theorem last=set_subset_intro(b,a,logic_curry(member));
  return logic_close(logic_rewrite(bool_implications_conjoin(first,last),set_extensionality(a,b)));
}
static Theorem inverse_projections_derive(const Symbol *v) {
  Theorem domain=logic_from_truth(boolean.True,inverse_projection(v[0],false));
  Theorem image=logic_from_truth(boolean.True,inverse_projection(v[0],true));
  return logic_close(bool_implications_conjoin(domain,image));
}
Theorem fun_inverse_projections(Symbol g) {
  static const ProofRecipe recipe={.name="inverse graph projections.v1",.arity=1,.equation=true,.derive_many=inverse_projections_derive};
  const Symbol v[]={g};Theorem result=proof_equation(proof_recipe_apply_many(&recipe,v));
  Symbol inv=fun_inverse(g),target=and(eq_value(fun_domain(inv),fun_image(g)),
                                     eq_value(fun_image(inv),fun_domain(g)));
  /* Specialization can retain named views from an earlier preparation.
   * Consumers of this graph API use the raw projection images. */
  return proof_trans(result,fol_equal(get_thm(result)->f,target));
}

/* Cancellation through an injective graph, on its domain. */
static Theorem injective_values_derive(const Symbol *v) {
  Symbol g=v[0],x=v[1],y=v[2],fx=fun_apply(g,x),fy=fun_apply(g,y);
  Symbol guard=and(fun_injective(g),and(and(set_in(x,fun_domain(g)),set_in(y,fun_domain(g))),eq_value(fx,fy)));
  Theorem function=logic_and_left(logic_extract(guard,fun_injective(g)));
  Theorem ex=graph_compose(bool_implications_conjoin(function,logic_extract(guard,set_in(x,fun_domain(g)))),fun_apply_edge(g,x));
  Theorem ey=graph_compose(bool_implications_conjoin(function,logic_extract(guard,set_in(y,fun_domain(g)))),fun_apply_edge(g,y));
  Theorem criterion=fun_injective_criteria(g);
  Theorem injective=fol_align_conclusion_bounded(logic_extract(guard,fun_injective(g)),get_thm(criterion)->out,NULL);
  Theorem criteria=logic_rewrite(injective,criterion);
  Theorem uniqueness=logic_and_right(logic_and_right(criteria));
  return apply_unique(uniqueness,pair(x,fx),pair(y,fy),ex,ey,logic_extract(guard,eq_value(fx,fy)));
}
Theorem fun_injective_values(Symbol g,Symbol x,Symbol y) {
  static const ProofRecipe recipe={.name="injective graph value cancellation.v1",.arity=3,.derive_many=injective_values_derive};
  const Symbol v[]={g,x,y};return proof_recipe_apply_many(&recipe,v);
}

/* A single edge is a bijection between the two singleton coordinate sets. */
static Theorem singleton_projection(Symbol edge,bool second) {
  Symbol g=set_singleton(edge),range=second?fun_image(g):fun_domain(g),op=second?boolean.P1:boolean.P0;
  Symbol target=set_singleton(unary(op,edge)),w=set_subset_witness(range,target),local=and(boolean.True,set_in(w,range)),e;
  Theorem origin=fun_projection_witness(g,w,second,logic_extract(local,set_in(w,range)),&e);
  Theorem equal=logic_rewrite(logic_and_left(origin),set_singleton_membership(e,edge));
  Theorem coordinate=fol_object_congruence(equal,unary(op,context.Bvar0));
  equal=logic_eq_transitive(logic_and_right(origin),coordinate);
  Theorem member=logic_rewrite_reverse(equal,set_singleton_membership(w,unary(op,edge)));
  Theorem first=set_subset_intro(range,target,logic_curry(member));
  w=set_subset_witness(target,range);local=and(boolean.True,set_in(w,target));
  equal=logic_rewrite(logic_extract(local,set_in(w,target)),set_singleton_membership(w,unary(op,edge)));
  member=logic_from_truth(local,proof_symm(set_singleton_contains(edge)));
  member=fun_projection_intro(g,w,edge,second,member,equal);
  Theorem last=set_subset_intro(target,range,logic_curry(member));
  return logic_close(logic_rewrite(bool_implications_conjoin(first,last),set_extensionality(range,target)));
}
static Theorem singleton_graph_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],edge=pair(a,b),g=set_singleton(edge);
  Symbol goal=fun_relation(g),e=fol_witness(goal,false),guard=and(boolean.True,set_in(e,g));
  Theorem equal=logic_rewrite(logic_extract(guard,set_in(e,g)),set_singleton_membership(e,edge));
  Theorem coordinates=fol_object_congruence(equal,pair(p0(context.Bvar0),p1(context.Bvar0)));
  Theorem shape=logic_eq_transitive(equal,logic_eq_symmetry(coordinates));
  Theorem relation=fol_all_intro(goal,logic_curry(shape)),uniqueness[2];
  for(unsigned i=0;i<2;++i) {
    goal=unique(g,i!=0);Symbol w=fol_witness(goal,false),x=p0(w),y=p1(w);
    Symbol key=i?boolean.P1:boolean.P0,value=i?boolean.P0:boolean.P1;
    guard=and(and(boolean.True,and(set_in(x,g),set_in(y,g))),eq_value(unary(key,x),unary(key,y)));
    Theorem left=logic_rewrite(logic_extract(guard,set_in(x,g)),set_singleton_membership(x,edge));
    Theorem right=logic_rewrite(logic_extract(guard,set_in(y,g)),set_singleton_membership(y,edge));
    equal=logic_eq_transitive(left,logic_eq_symmetry(right));
    equal=fol_object_congruence(equal,unary(value,context.Bvar0));
    uniqueness[i]=fol_all_intro(goal,logic_curry(logic_curry(equal)));
  }
  Theorem conditions=bool_implications_conjoin(relation,bool_implications_conjoin(uniqueness[0],uniqueness[1]));
  Theorem injection=logic_rewrite_reverse(conditions,fun_injective_criteria(g));
  Theorem domain=logic_from_truth(boolean.True,singleton_projection(edge,false));
  Theorem image=logic_from_truth(boolean.True,singleton_projection(edge,true));
  return logic_close(bool_implications_conjoin(injection,bool_implications_conjoin(domain,image)));
}
Theorem fun_singleton_properties(Symbol a,Symbol b) {
  static const ProofRecipe recipe={.library=true,.name="singleton graph bijection.v1",.arity=2,.equation=true,.derive_many=singleton_graph_derive};
  const Symbol v[]={a,b};return proof_recipe_apply_many(&recipe,v);
}

/* Shared projection laws for image-defined graph maps. */
static Theorem image_projection_match(Theorem t,Symbol target) {
  return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));
}
static Theorem image_graph_projection(Symbol a,Symbol body,bool second_coordinate) {
  theory_require(!second_coordinate || body==context.Bvar0,"identity graph range");
  Symbol coordinate=second_coordinate?boolean.P1:boolean.P0;
  Symbol map=term(boolean.Pair,context.Bvar0,body),g=set_image(a,map),dom=second_coordinate?fun_image(g):fun_domain(g);
  Symbol w=set_subset_witness(dom,a),guard=set_in(w,dom),e;
  Theorem origin=fun_projection_witness(g,w,second_coordinate,logic_assume(guard),&e);
  Theorem from=logic_rewrite(logic_and_left(origin),set_image_membership(e,a,map));
  Symbol x=fol_witness(get_thm(from)->y,true);from=fol_exists_eliminate(from);
  Symbol value=get_thm(fol_value(x,body))->f;
  from=image_projection_match(from,and(set_in(x,a),eq_value(e,term(boolean.Pair,x,value))));
  Theorem key=logic_eq_argument(coordinate,logic_and_right(from),e,false);
  key=image_projection_match(key,eq_value(unary(coordinate,e),x));
  key=logic_eq_transitive(logic_and_right(origin),key);
  Theorem member=logic_eq_rewrite(logic_and_left(from),logic_eq_argument(sets.In,logic_eq_symmetry(key),a,false));
  Theorem first=set_subset_intro(dom,a,logic_from_truth(boolean.True,proof_equation(member)));
  w=set_subset_witness(a,dom);guard=set_in(w,a);value=get_thm(fol_value(w,body))->f;
  e=term(boolean.Pair,w,value);
  Theorem law=set_image_membership(e,a,map);
  Theorem equal=logic_from_truth(guard,proof_equation(eq_reflexive(e)));
  member=fol_exists_intro(get_thm(law)->f,w,bool_implications_conjoin(logic_assume(guard),equal));
  member=logic_rewrite_reverse(image_projection_match(member,get_thm(law)->f),law);
  member=fun_projection_member(g,e,second_coordinate,member);
  member=image_projection_match(member,set_in(w,dom));
  Theorem second=set_subset_intro(a,dom,logic_from_truth(boolean.True,proof_equation(member)));
  return logic_close(logic_rewrite(bool_implications_conjoin(first,second),set_extensionality(dom,a)));
}
static Theorem image_graph_domain_derive(const Symbol *v) { return image_graph_projection(v[0],v[1],false); }
Theorem fun_image_domain(Symbol a,Symbol body) {
  static const ProofRecipe recipe={.name="image graph domain.v1",.arity=2,.equation=true,.derive_many=image_graph_domain_derive};
  const Symbol v[]={a,body};return proof_recipe_apply_many(&recipe,v);
}

static Theorem identity_range_derive(const Symbol *v) {
  return image_graph_projection(v[0],context.Bvar0,true);
}
Theorem fun_identity_range(Symbol a) {
  static const ProofRecipe recipe={.name="identity graph range.v1",.arity=1,.equation=true,.derive_many=identity_range_derive};
  const Symbol v[]={a};return proof_recipe_apply_many(&recipe,v);
}

/* Named graph construction is the public interface. Its laws specialize the
 * existing image-graph lemmas; each bridge is itself a shared recipe. */
static Symbol function_graph_operator(DefinitionState *s) {
  Symbol op=require_function_graph(s);
  proof_recipes_add_constructor(op);
  return op;
}
Symbol fun_graph(DefinitionState *s,Symbol a,Symbol body) {
  return term(function_graph_operator(s),a,body);
}
static Theorem graph_function_derive(Symbol op,Symbol a,Symbol body,Symbol unused) {
  (void)unused;
  Theorem law=fun_image_function(a,body);
  return proof_trans(law,fol_equal(get_thm(law)->f,fun_function(term(op,a,body))));
}
Theorem fun_graph_function(DefinitionState *s,Symbol a,Symbol body) {
  ProofRecipe recipe={.library=true,.name="functionGraph functionality.v1",.arity=2,.equation=true,
    .parameter=function_graph_operator(s),.derive_for=graph_function_derive};
  return proof_recipe_apply(&recipe,a,body,Y);
}
static Theorem graph_domain_derive(Symbol op,Symbol a,Symbol body,Symbol unused) {
  (void)unused;
  Theorem law=fun_image_domain(a,body);
  return proof_trans(law,fol_equal(get_thm(law)->f,eq_value(fun_domain(term(op,a,body)),a)));
}
Theorem fun_graph_domain(DefinitionState *s,Symbol a,Symbol body) {
  ProofRecipe recipe={.library=true,.name="functionGraph domain.v1",.arity=2,.equation=true,
    .parameter=function_graph_operator(s),.derive_for=graph_domain_derive};
  return proof_recipe_apply(&recipe,a,body,Y);
}
static Theorem graph_value_derive(Symbol op,Symbol a,Symbol body,Symbol x) {
  /* A fresh raw-image recipe may evaluate a generic image back to the named
     graph under the caller's fold. Keep its representation consistent while
     deriving it, then restore the named interface for the explicit bridge. */
  FolFold rawGraph;fol_unfold_begin(&rawGraph,op);
  Theorem law=fun_image_value(a,body,x);
  fol_fold_end(&rawGraph);
  /* Explicitly lift the definition through the application body. FOL matching
     must not unfold a constructor which the caller deliberately keeps folded. */
  Theorem definition=theory_node(op).definition;ThmBody d=*get_thm(definition);
  Theorem left=proof_template_substitute(d.x,a,body),right=proof_template_substitute(d.y,a,body);
  Theorem application=proof_app(d.f,get_thm(left)->out,get_thm(right)->out),substituted=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,left,right,application,substituted),"functionGraph application definition");
  Theorem expansion=proof_equation_symm(substituted);
  Symbol raw=set_image(a,pair(context.Bvar0,body));
  expansion=proof_trans(expansion,fol_equal(get_thm(expansion)->f,raw));
  Theorem lifted=proof_diagonal_congruence(context.Lift,expansion);
  Theorem membership=proof_congruence(sets.In,proof_refl(pair(ctx_lift(x),context.Bvar0)),lifted);
  Theorem value=proof_diagonal_congruence(quantifiers.Choice,membership);
  Theorem rewrite=proof_congruence(equality_axioms.Eq,proof_symm(value),proof_refl(ctx_let(x,body)));
  law=logic_rewrite(law,fol_equal(get_thm(law)->y,get_thm(rewrite)->out));
  return logic_rewrite(law,rewrite);
}
Theorem fun_graph_value(DefinitionState *s,Symbol a,Symbol body,Symbol x) {
  ProofRecipe recipe={.library=true,.name="functionGraph application.v1",.arity=3,
    .parameter=function_graph_operator(s),.derive_for=graph_value_derive};
  return proof_recipe_apply(&recipe,a,body,x);
}
static Theorem graph_congruence_derive(Symbol op,Symbol a,Symbol first,Symbol second) {
  Symbol left=term(op,a,first),right=term(op,a,second),g=all_in(a,eq_value(first,second));
  Theorem domains[2]={graph_domain_derive(op,a,first,Y),graph_domain_derive(op,a,second,Y)};
  Theorem same=logic_eq_transitive(logic_from_truth(g,domains[0]),logic_eq_symmetry(logic_from_truth(g,domains[1])));
  Theorem functions=bool_implications_conjoin(logic_from_truth(g,graph_function_derive(op,a,first,Y)),
    logic_from_truth(g,graph_function_derive(op,a,second,Y)));
  Symbol body=eq_value(fun_apply(ctx_lift(left),context.Bvar0),fun_apply(ctx_lift(right),context.Bvar0)),
    all=all_in(fun_domain(left),body),k=fol_witness(all,false),h=and(g,set_in(k,fun_domain(left)));
  Theorem bound=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),
    logic_eq_argument(sets.In,logic_from_truth(h,domains[0]),k,true),NULL);
  Theorem middle=fol_apply_bounded(fol_all_eliminate(logic_extract(h,g),k),bound,NULL);
  middle=fol_align_conclusion(middle,eq_value(ctx_let(k,first),ctx_let(k,second)));
  Theorem lv=bool_implication_transitive(bound,graph_value_derive(op,a,first,k));
  Theorem rv=bool_implication_transitive(bound,graph_value_derive(op,a,second,k));
  Theorem value=logic_eq_transitive(logic_eq_transitive(lv,middle),logic_eq_symmetry(rv));
  Theorem pointwise=fol_all_intro(all,logic_curry(value));
  return graph_compose(bool_implications_conjoin(functions,bool_implications_conjoin(same,pointwise)),fun_extensionality(left,right));
}
Theorem fun_graph_congruence(DefinitionState*s,Symbol a,Symbol first,Symbol second) {
  ProofRecipe recipe={.library=true,.name="functionGraph pointwise congruence.v1",.arity=3,
    .parameter=function_graph_operator(s),.derive_for=graph_congruence_derive};
  return proof_recipe_apply(&recipe,a,first,second);
}
static Theorem graph_membership_derive(Symbol op,Symbol a,Symbol body,Symbol e) {
  Symbol raw=set_image(a,pair(context.Bvar0,body));
  Theorem expansion=fol_equal(term(op,a,body),raw);
  return proof_trans(proof_congruence(sets.In,proof_refl(e),expansion),set_image_membership(e,a,pair(context.Bvar0,body)));
}
Theorem fun_graph_membership(DefinitionState *s,Symbol a,Symbol body,Symbol e) {
  ProofRecipe recipe={.name="functionGraph membership.v1",.arity=3,.equation=true,
    .parameter=function_graph_operator(s),.derive_for=graph_membership_derive};
  return proof_recipe_apply(&recipe,a,body,e);
}
Theorem fun_graph_witness(DefinitionState *s,Symbol a,Symbol body,Symbol e,Theorem member,Symbol *x) {
  ScratchMark mark=theory_scratch_mark();
  Theorem exists=logic_rewrite(member,fun_graph_membership(s,a,body,e));
  *x=fol_witness(get_thm(exists)->y,true);
  Theorem result=fol_exists_eliminate(exists);
  Symbol value=get_thm(fol_value(*x,body))->f;
  return theory_scratch_return(mark,image_projection_match(result,and(set_in(*x,a),eq_value(e,pair(*x,value)))));
}
static Theorem graph_identity_range_derive(Symbol op,Symbol a,Symbol unused,Symbol ignored) {
  (void)unused;(void)ignored;
  FolFold raw;
  fol_unfold_begin(&raw,op);
  Theorem law=fun_identity_range(a);
  Theorem result=proof_trans(law,fol_equal(get_thm(law)->f,eq_value(fun_image(term(op,a,context.Bvar0)),a)));
  fol_fold_end(&raw);
  return result;
}
Theorem fun_graph_identity_range(DefinitionState *s,Symbol a) {
  ProofRecipe recipe={.name="functionGraph identity range.v1",.arity=1,.equation=true,
    .parameter=function_graph_operator(s),.derive_for=graph_identity_range_derive};
  return proof_recipe_apply(&recipe,a,Y,Y);
}

static Theorem graph_range_raw_derive(const Symbol *v) {
  Symbol a=v[0],body=v[1],map=pair(context.Bvar0,body),g=set_image(a,map),im=fun_image(g),target=set_image(a,body);
  Symbol z=set_subset_witness(im,target),guard=set_in(z,im),e;
  Theorem projected=fun_projection_witness(g,z,true,logic_assume(guard),&e);
  Theorem origin=logic_rewrite(logic_and_left(projected),set_image_membership(e,a,map));
  Symbol x=fol_witness(get_thm(origin)->y,true),value=get_thm(fol_value(x,body))->f;origin=fol_exists_eliminate(origin);
  origin=image_projection_match(origin,and(set_in(x,a),eq_value(e,pair(x,value))));
  Theorem equal=logic_eq_argument(boolean.P1,logic_and_right(origin),e,false);
  equal=image_projection_match(equal,eq_value(p1(e),value));equal=logic_eq_transitive(logic_and_right(projected),equal);
  Theorem law=set_image_membership(z,a,body);
  Theorem member=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_left(origin),equal));
  member=logic_rewrite_reverse(member,law);
  Theorem first=set_subset_intro(im,target,logic_from_truth(boolean.True,proof_equation(member)));
  z=set_subset_witness(target,im);guard=set_in(z,target);law=set_image_membership(z,a,body);
  origin=logic_rewrite(logic_assume(guard),law);x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  value=get_thm(fol_value(x,body))->f;origin=image_projection_match(origin,and(set_in(x,a),eq_value(z,value)));
  e=pair(x,value);law=set_image_membership(e,a,map);
  member=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(logic_and_left(origin),refl(guard,e)));
  member=logic_rewrite_reverse(member,law);
  equal=image_projection_match(logic_and_right(origin),eq_value(z,p1(e)));
  member=fun_projection_intro(g,z,e,true,member,equal);
  Theorem second=set_subset_intro(target,im,logic_from_truth(boolean.True,proof_equation(member)));
  return logic_close(logic_rewrite(bool_implications_conjoin(first,second),set_extensionality(im,target)));
}
static Theorem graph_range_derive(Symbol op,Symbol a,Symbol body,Symbol unused) {
  (void)unused;static const ProofRecipe raw={.name="image graph range.v1",.arity=2,.equation=true,.derive_many=graph_range_raw_derive};
  FolFold unfolded;
  fol_unfold_begin(&unfolded,op);
  Symbol args[]={a,body};Theorem law=proof_recipe_apply_many(&raw,args);
  Theorem result=proof_trans(law,fol_equal(get_thm(law)->f,eq_value(fun_image(term(op,a,body)),set_image(a,body))));
  fol_fold_end(&unfolded);
  return result;
}
Theorem fun_graph_range(DefinitionState *s,Symbol a,Symbol body) {
  ProofRecipe r={.library=true,.name="functionGraph range.v1",.arity=2,.equation=true,.parameter=function_graph_operator(s),.derive_for=graph_range_derive};
  return proof_recipe_apply(&r,a,body,Y);
}
static Theorem graph_range_subset_derive(Symbol op,Symbol a,Symbol body,Symbol target) {
  Symbol graph=term(op,a,body),range=fun_image(graph);
  Symbol all=all_in(a,set_in(body,ctx_lift(target)));
  Symbol z=set_subset_witness(range,target),guard=and(all,set_in(z,range));
  Theorem equality=logic_from_truth(guard,graph_range_derive(op,a,body,Y));
  Theorem member=logic_eq_rewrite(logic_and_right(logic_assume(guard)),logic_eq_argument(sets.In,equality,z,true));
  Theorem origin=logic_rewrite(member,set_image_membership(z,a,body));
  Symbol x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);
  Theorem value=logic_apply(fol_all_eliminate(logic_and_left(logic_assume(guard)),x),logic_and_left(origin));
  Theorem transport=logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(origin)),target,false);
  value=logic_eq_rewrite(value,transport);
  return set_subset_intro(range,target,logic_curry(value));
}
Theorem fun_graph_range_subset(DefinitionState *s,Symbol a,Symbol body,Symbol target) {
  ProofRecipe r={.library=true,.name="functionGraph range inclusion.v1",.arity=3,.parameter=function_graph_operator(s),.derive_for=graph_range_subset_derive};
  return proof_recipe_apply(&r,a,body,target);
}
Symbol fun_graph_injectivity_predicate(Symbol a,Symbol body) {
  Symbol x=p0(context.Bvar0),y=p1(context.Bvar0),shift=ctx_comp(body,ctx_keep(context.Tail));
  return quant_all_implies(and(set_in(x,ctx_lift(a)),set_in(y,ctx_lift(a))),implies(eq_value(ctx_let(x,shift),ctx_let(y,shift)),eq_value(x,y)));
}
static Theorem image_graph_injective_derive(const Symbol *v) {
  Symbol a=v[0],body=v[1],g=set_image(a,pair(context.Bvar0,body)),guard=fun_graph_injectivity_predicate(a,body);
  Theorem function=logic_from_truth(guard,fun_image_function(a,body));
  Symbol uq=unique(g,true),w=fol_witness(uq,false),p=p0(w),q=p1(w),key=eq_value(p1(p),p1(q));
  Symbol local=and(and(guard,and(set_in(p,g),set_in(q,g))),key);
  Theorem left=logic_rewrite(logic_extract(local,set_in(p,g)),set_image_membership(p,a,pair(context.Bvar0,body)));
  Theorem right=logic_rewrite(logic_extract(local,set_in(q,g)),set_image_membership(q,a,pair(context.Bvar0,body)));
  Symbol x=fol_witness(get_thm(left)->y,true),y=fol_witness(get_thm(right)->y,true);
  left=fol_exists_eliminate(left);right=fol_exists_eliminate(right);
  Symbol fx=get_thm(fol_value(x,body))->f,fy=get_thm(fol_value(y,body))->f;
  left=image_projection_match(left,and(set_in(x,a),eq_value(p,pair(x,fx))));
  right=image_projection_match(right,and(set_in(y,a),eq_value(q,pair(y,fy))));
  Theorem pe=logic_and_right(left),qe=logic_and_right(right);
  Theorem px=image_projection_match(logic_eq_congruence(boolean.P1,pe,pe),eq_value(p1(p),fx));
  Theorem qy=image_projection_match(logic_eq_congruence(boolean.P1,qe,qe),eq_value(p1(q),fy));
  Theorem eq=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(px),logic_extract(local,key)),qy);
  Theorem cancel=fol_all_eliminate(logic_extract(local,guard),pair(x,y));
  Symbol claim=implies(and(set_in(x,a),set_in(y,a)),implies(eq_value(fx,fy),eq_value(x,y)));
  cancel=image_projection_match(cancel,claim);
  cancel=logic_apply(logic_apply(cancel,bool_implications_conjoin(logic_and_left(left),logic_and_left(right))),eq);
  px=image_projection_match(logic_eq_congruence(boolean.P0,pe,pe),eq_value(p0(p),x));
  qy=image_projection_match(logic_eq_congruence(boolean.P0,qe,qe),eq_value(p0(q),y));
  eq=logic_eq_transitive(logic_eq_transitive(px,cancel),logic_eq_symmetry(qy));
  Theorem injectivity=fol_all_intro(uq,logic_curry(logic_curry(eq)));
  Theorem conditions=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),injectivity));
  /* A caller may keep functionGraph folded while this recipe uses its image
   * representation. Align the proved criteria explicitly, including when the
   * recipe is first prepared in that scope. */
  return fol_rewrite_reverse(conditions,fun_injective_criteria(g));
}
static Theorem graph_injective_derive(Symbol op,Symbol a,Symbol body,Symbol unused) {
  (void)unused;static const ProofRecipe raw={.name="injective image graph from values.v1",.arity=2,.derive_many=image_graph_injective_derive};
  /* The raw image proof must use one representation even when its first
   * caller keeps functionGraph folded. Restore the caller's scope afterward. */
  FolFold unfolded;fol_unfold_begin(&unfolded,op);
  Symbol args[]={a,body};Theorem law=proof_recipe_apply_many(&raw,args);
  Theorem result=logic_rewrite(law,fol_equal(get_thm(law)->y,fun_injective(term(op,a,body))));
  fol_fold_end(&unfolded);return result;
}
Theorem fun_graph_injective(DefinitionState *s,Symbol a,Symbol body) {
  ProofRecipe r={.name="functionGraph injective from values.v1",.arity=2,.parameter=function_graph_operator(s),.derive_for=graph_injective_derive};
  return proof_recipe_apply(&r,a,body,Y);
}

Symbol fun_image_pair_equivalence(Symbol a,Symbol f,Symbol g){
  Symbol p=context.Bvar0,x=p0(p),y=p1(p),tail=ctx_keep(context.Tail);
  Symbol f1=ctx_comp(f,tail),g1=ctx_comp(g,tail);
  Symbol left=eq_value(ctx_let(x,f1),ctx_let(y,f1));
  Symbol right=eq_value(ctx_let(x,g1),ctx_let(y,g1));
  return quant_all_implies(and(set_in(x,ctx_lift(a)),set_in(y,ctx_lift(a))),eq_value(left,right));
}

static Theorem image_pair_origin(Symbol a,Symbol f,Symbol g,Symbol z,Theorem member,Symbol *root){
  Symbol h=get_thm(member)->x;
  Theorem raw=fol_rewrite(member,set_image_membership(z,a,pair(f,g)));
  *root=fol_witness(get_thm(raw)->y,true);
  Theorem origin=fol_exists_eliminate(raw);
  Theorem value=fol_value(*root,pair(f,g));
  Theorem actual=logic_from_truth(h,proof_equation(eq_introduce(value)));
  Theorem given=logic_and_right(origin);
  ThmBody from=*get_thm(theory_node(get_thm(given)->y).definition);
  actual=fol_align_conclusion(actual,eq_value(from.y,get_thm(value)->f));
  return bool_implications_conjoin(logic_and_left(origin),logic_eq_transitive(given,actual));
}

static Theorem image_pair_second(const Symbol *v,Symbol graph,Symbol guard,bool reverse){
  Symbol a=v[0],f=v[1],g=v[2],key=reverse?boolean.P1:boolean.P0,value=reverse?boolean.P0:boolean.P1;
  Symbol all=unique(graph,reverse),p=fol_witness(all,false),x=p0(p),y=p1(p),i,j;
  Symbol xMember=set_in(x,graph),yMember=set_in(y,graph);
  Symbol equal=eq_value(unary(key,x),unary(key,y)),h=and(and(guard,and(xMember,yMember)),equal);
  Theorem left=image_pair_origin(a,f,g,x,logic_extract(h,xMember),&i);
  Theorem right=image_pair_origin(a,f,g,y,logic_extract(h,yMember),&j);
  Theorem xEq=logic_and_right(left),yEq=logic_and_right(right);
  Symbol first[2]={get_thm(fol_value(i,f))->f,get_thm(fol_value(i,g))->f};
  Symbol second[2]={get_thm(fol_value(j,f))->f,get_thm(fol_value(j,g))->f};
  unsigned k=reverse?1:0,o=1-k;
  Theorem xKey=fol_align_conclusion(logic_eq_congruence(key,xEq,xEq),eq_value(unary(key,x),first[k]));
  Theorem yKey=fol_align_conclusion(logic_eq_congruence(key,yEq,yEq),eq_value(unary(key,y),second[k]));
  Theorem keys=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(xKey),logic_extract(h,equal)),yKey);
  Theorem lookup=fol_all_eliminate(logic_extract(h,guard),pair(i,j));
  Theorem source=bool_implications_conjoin(logic_and_left(left),logic_and_left(right));
  Symbol claim=eq_value(eq_value(first[0],second[0]),eq_value(first[1],second[1]));
  lookup=fol_align_conclusion(lookup,implies(and(set_in(i,a),set_in(j,a)),claim));
  Theorem equiv=logic_apply(lookup,source);
  Theorem values=logic_eq_rewrite(keys,reverse?logic_eq_symmetry(equiv):equiv);
  Theorem xVal=fol_align_conclusion(logic_eq_congruence(value,xEq,xEq),eq_value(unary(value,x),first[o]));
  Theorem yVal=fol_align_conclusion(logic_eq_congruence(value,yEq,yEq),eq_value(unary(value,y),second[o]));
  Theorem joined=logic_eq_transitive(logic_eq_transitive(xVal,values),logic_eq_symmetry(yVal));
  return fol_all_intro(all,logic_curry(logic_curry(joined)));
}

static Theorem image_pair_relation(const Symbol *v,Symbol graph,Symbol guard){
  Symbol all=fun_relation(graph),e=fol_witness(all,false),h=and(guard,set_in(e,graph)),i;
  Theorem origin=image_pair_origin(v[0],v[1],v[2],e,logic_and_right(logic_assume(h)),&i);
  Symbol f=get_thm(fol_value(i,v[1]))->f,g=get_thm(fol_value(i,v[2]))->f;
  Theorem equal=fol_align_conclusion(logic_and_right(origin),eq_value(e,pair(f,g)));
  Theorem shape=fol_object_congruence(logic_eq_symmetry(equal),pair(p0(context.Bvar0),p1(context.Bvar0)));
  shape=fol_align_conclusion(shape,eq_value(pair(f,g),pair(p0(e),p1(e))));
  return fol_all_intro(all,logic_curry(logic_eq_transitive(equal,shape)));
}

static Theorem image_pair_bijection_derive(const Symbol *v){
  Symbol a=v[0],f=v[1],g=v[2],body=pair(f,g),graph=set_image(a,body),guard=fun_image_pair_equivalence(a,f,g);
  Theorem left=image_pair_second(v,graph,guard,false),right=image_pair_second(v,graph,guard,true);
  Theorem relation=image_pair_relation(v,graph,guard);
  Theorem data=bool_implications_conjoin(relation,bool_implications_conjoin(left,right));
  Theorem injective=fol_rewrite_reverse(data,fun_injective_criteria(graph));
  Theorem source=set_image_composition(a,body,p0(context.Bvar0));
  Theorem target=set_image_composition(a,body,p1(context.Bvar0));
  source=proof_trans(source,fol_equal(get_thm(source)->f,set_image(a,f)));
  target=proof_trans(target,fol_equal(get_thm(target)->f,set_image(a,g)));
  Theorem domain=logic_from_truth(guard,proof_equation(eq_introduce(source)));
  Theorem image=logic_from_truth(guard,proof_equation(eq_introduce(target)));
  return bool_implications_conjoin(injective,bool_implications_conjoin(domain,image));
}

Theorem fun_image_pair_bijection(Symbol a,Symbol f,Symbol g){
  static const ProofRecipe recipe={.library=true,.name="image pair bijection from equal fibres.v1",.arity=3,.derive_many=image_pair_bijection_derive};
  const Symbol args[]={a,f,g};
  return proof_recipe_apply_many(&recipe,args);
}

static Theorem injectivity_union_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],body=v[2],u=set_union2(a,b),ia=set_image(a,body),ib=set_image(b,body);
  Symbol pa=fun_graph_injectivity_predicate(a,body),pb=fun_graph_injectivity_predicate(b,body),dj=set_disjoint(ia,ib),guard=and(pa,and(pb,dj));
  Symbol goal=fun_graph_injectivity_predicate(u,body),w=fol_witness(goal,false),x=p0(w),y=p1(w);
  Symbol fx=get_thm(fol_value(x,body))->f,fy=get_thm(fol_value(y,body))->f,key=eq_value(fx,fy),members=and(set_in(x,u),set_in(y,u)),local=and(and(guard,members),key);
  Theorem xc=logic_rewrite(logic_extract(local,set_in(x,u)),set_union2_membership(x,a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol first=i?b:a,firstguard=and(local,set_in(x,first));
    Theorem yc=logic_rewrite(logic_extract(firstguard,set_in(y,u)),set_union2_membership(y,a,b)),cases[2];
    for(unsigned j=0;j<2;++j) {
      Symbol second=j?b:a,g=and(firstguard,set_in(y,second));
      if(i==j) {
        Theorem law=fol_all_eliminate(logic_extract(g,i?pb:pa),pair(x,y));
        law=image_projection_match(law,implies(and(set_in(x,first),set_in(y,first)),implies(key,eq_value(x,y))));
        cases[j]=logic_apply(logic_apply(law,bool_implications_conjoin(logic_extract(g,set_in(x,first)),logic_extract(g,set_in(y,first)))),logic_extract(g,key));
      } else {
        Theorem ml=set_image_membership(fx,first,body),mr=set_image_membership(fy,second,body);
        Theorem left=fol_exists_intro(get_thm(ml)->f,x,bool_implications_conjoin(logic_extract(g,set_in(x,first)),refl(g,fx)));
        Theorem right=fol_exists_intro(get_thm(mr)->f,y,bool_implications_conjoin(logic_extract(g,set_in(y,second)),refl(g,fy)));
        left=logic_rewrite_reverse(left,ml);right=logic_rewrite_reverse(right,mr);
        if(!i) {
          right=logic_eq_rewrite(right,logic_eq_argument(sets.In,logic_eq_symmetry(logic_extract(g,key)),ib,false));
          cases[j]=logic_contradiction(right,set_disjoint_member(ia,ib,fx,logic_extract(g,dj),left),eq_value(x,y));
        } else {
          left=logic_eq_rewrite(left,logic_eq_argument(sets.In,logic_extract(g,key),ib,false));
          cases[j]=logic_contradiction(left,set_disjoint_member(ia,ib,fy,logic_extract(g,dj),right),eq_value(x,y));
        }
      }
    }
    branches[i]=logic_or_cases(yc,cases[0],cases[1]);
  }
  return fol_all_intro(goal,logic_curry(logic_curry(logic_or_cases(xc,branches[0],branches[1]))));
}
Theorem fun_graph_injectivity_union(Symbol a,Symbol b,Symbol body) {
  static const ProofRecipe r={.name="injectivity on disjoint image union.v1",.arity=3,.derive_many=injectivity_union_derive};
  Symbol v[]={a,b,body};return proof_recipe_apply_many(&r,v);
}

/* A range interface for arbitrary function graphs, not just constructors. */
static Theorem range_subset_derive(Symbol graph,Symbol target,Symbol unused) {
  (void)unused;Symbol range=fun_image(graph),domain=fun_domain(graph);
  Symbol every=all_in(domain,set_in(fun_apply(ctx_lift(graph),context.Bvar0),ctx_lift(target)));
  Symbol premise=and(fun_function(graph),every),z=set_subset_witness(range,target),guard=and(premise,set_in(z,range));
  Theorem given=logic_and_left(logic_assume(guard)),function=logic_and_left(given);Symbol e;
  Theorem origin=fun_projection_witness(graph,z,true,logic_and_right(logic_assume(guard)),&e),member=logic_and_left(origin),same=logic_and_right(origin);
  Theorem described=graph_compose(bool_implications_conjoin(function,member),fun_edge_description(graph,e));
  Theorem projection=fol_object_congruence(described,p1(context.Bvar0));
  Symbol value=fun_apply(graph,p0(e));projection=logic_rewrite(projection,fol_equal(get_thm(projection)->y,eq_value(p1(e),value)));
  same=logic_eq_transitive(same,projection);
  Theorem index=fun_projection_member(graph,e,false,member);
  Theorem result=logic_apply(fol_all_eliminate(logic_and_right(given),p0(e)),index);
  result=image_projection_match(result,set_in(value,target));
  result=logic_eq_rewrite(result,logic_eq_argument(sets.In,logic_eq_symmetry(same),target,false));
  return set_subset_intro(range,target,logic_curry(result));
}
Theorem fun_range_subset(Symbol graph,Symbol target) {
  static const ProofRecipe recipe={.library=true,.name="function range inclusion by values.v1",.arity=2,.derive=range_subset_derive};
  return proof_recipe_apply(&recipe,graph,target,Y);
}

/* An involution onto its own domain is automatically surjective there. */
Symbol fun_value_injectivity(Symbol g) {
  Symbol x=p0(context.Bvar0),y=p1(context.Bvar0),d=ctx_lift(fun_domain(g));
  return quant_all_implies(and(set_in(x,d),set_in(y,d)),
    implies(eq_value(fun_apply(ctx_lift(g),x),fun_apply(ctx_lift(g),y)),eq_value(x,y)));
}
static Theorem injective_from_values_derive(const Symbol *v) {
  Symbol g=v[0],guard=and(fun_function(g),fun_value_injectivity(g));
  Theorem function=logic_and_left(logic_assume(guard));
  Symbol uq=unique(g,true),w=fol_witness(uq,false),p=p0(w),q=p1(w);
  Symbol h=and(and(guard,and(set_in(p,g),set_in(q,g))),eq_value(p1(p),p1(q)));
  Theorem values[2],domains[2];Symbol edges[]={p,q};
  for(unsigned i=0;i<2;++i) {
    Symbol e=edges[i];Theorem member=logic_extract(h,set_in(e,g));
    Theorem shape=graph_compose(bool_implications_conjoin(logic_weaken(h,function),member),fun_edge_description(g,e));
    values[i]=fol_align_conclusion(fol_object_congruence(shape,p1(context.Bvar0)),eq_value(p1(e),fun_apply(g,p0(e))));
    domains[i]=fun_projection_member(g,e,false,member);
  }
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(values[0]),logic_extract(h,eq_value(p1(p),p1(q)))),values[1]);
  Theorem rule=fol_all_eliminate(logic_extract(h,fun_value_injectivity(g)),pair(p0(p),p0(q)));
  rule=fol_align_conclusion(rule,implies(and(set_in(p0(p),fun_domain(g)),set_in(p0(q),fun_domain(g))),
    implies(eq_value(fun_apply(g,p0(p)),fun_apply(g,p0(q))),eq_value(p0(p),p0(q)))));
  Theorem equal=logic_apply(logic_apply(rule,bool_implications_conjoin(domains[0],domains[1])),same);
  Theorem injectivity=fol_all_intro(uq,logic_curry(logic_curry(equal)));
  Theorem conditions=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),injectivity));
  return fol_rewrite_reverse(conditions,fun_injective_criteria(g));
}
Theorem fun_injective_from_values(Symbol g) {
  static const ProofRecipe r={.library=true,.name="function injectivity from pointwise cancellation.v1",.arity=1,.derive_many=injective_from_values_derive};
  Symbol v[]={g};return proof_recipe_apply_many(&r,v);
}

static Theorem involution_range_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0],d=fun_domain(g),r=fun_image(g);
  Symbol b=context.Bvar0,gb=fun_apply(ctx_lift(g),b);
  Symbol q=all_in(d,and(set_in(gb,ctx_lift(d)),eq_value(fun_apply(ctx_lift(g),gb),b)));
  Symbol guard=and(fun_function(g),q);
  Theorem function=logic_and_left(logic_assume(guard)),law=logic_and_right(logic_assume(guard));
  Symbol closed=all_in(d,set_in(gb,ctx_lift(d))),x=fol_witness(closed,false);
  Symbol h=and(guard,set_in(x,d));
  Theorem at=logic_apply(fol_all_eliminate(logic_weaken(h,law),x),logic_and_right(logic_assume(h)));
  at=fol_align_conclusion(at,and(set_in(fun_apply(g,x),d),eq_value(fun_apply(g,fun_apply(g,x)),x)));
  Theorem all=fol_all_intro(closed,logic_curry(logic_and_left(at)));
  Theorem forward=graph_compose(bool_implications_conjoin(function,all),fun_range_subset(g,d));
  x=set_subset_witness(d,r);h=and(guard,set_in(x,d));
  at=logic_apply(fol_all_eliminate(logic_weaken(h,law),x),logic_and_right(logic_assume(h)));
  at=fol_align_conclusion(at,and(set_in(fun_apply(g,x),d),eq_value(fun_apply(g,fun_apply(g,x)),x)));
  Theorem range=graph_compose(
    bool_implications_conjoin(logic_weaken(h,function),logic_and_left(at)),fun_apply_range(g,fun_apply(g,x)));
  Theorem member=logic_eq_rewrite(range,logic_eq_argument(sets.In,logic_and_right(at),r,false));
  Theorem backward=set_subset_intro(d,r,logic_curry(member));
  Theorem result=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(r,d));
  return theory_scratch_return(mark,result);
}
Theorem fun_involution_range(Symbol graph) {
  static const ProofRecipe r={.library=true,.name="involution range equals domain.v1",.arity=1,.derive_many=involution_range_derive};
  Symbol v[]={graph};return proof_recipe_apply_many(&r,v);
}

/* Evaluation enumerates precisely the image of any function graph. */
static Theorem range_evaluation_derive(Symbol graph,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol domain=fun_domain(graph),range=fun_image(graph),body=fun_apply(ctx_lift(graph),context.Bvar0),target=set_image(domain,body),guard=fun_function(graph);
  Theorem law=fun_range_subset(graph,target);Symbol every=all_in(domain,set_in(body,ctx_lift(target))),x=fol_witness(every,false);
  Symbol local=and(guard,set_in(x,domain)),value=fun_apply(graph,x);
  Theorem member=image_projection_match(logic_and_right(logic_assume(local)),set_in(x,domain)),imageLaw=set_image_membership(value,domain,body);
  Theorem inside=fol_exists_intro(get_thm(imageLaw)->f,x,bool_implications_conjoin(member,refl(local,value)));
  inside=logic_rewrite_reverse(inside,imageLaw);
  Theorem all=fol_all_intro(every,logic_curry(inside));
  Theorem forward=graph_compose(bool_implications_conjoin(logic_assume(guard),all),law);
  Symbol z=set_subset_witness(target,range);local=and(guard,set_in(z,target));
  Theorem origin=logic_rewrite(logic_and_right(logic_assume(local)),set_image_membership(z,domain,body));x=fol_witness(get_thm(origin)->y,true);origin=fol_exists_eliminate(origin);value=fun_apply(graph,x);
  origin=image_projection_match(origin,and(set_in(x,domain),eq_value(z,value)));
  member=graph_compose(bool_implications_conjoin(logic_and_left(logic_assume(local)),logic_and_left(origin)),fun_apply_range(graph,x));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_right(origin)),range,false));
  Theorem backward=set_subset_intro(target,range,logic_curry(member));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(range,target));
}
Theorem fun_range_evaluation(Symbol graph) {
  static const ProofRecipe r={.library=true,.name="function range by domain evaluation.v1",.arity=1,.derive=range_evaluation_derive};
  return proof_recipe_apply(&r,graph,Y,Y);
}

/* Extensionality by actual graph edges, with no pair-surjectivity premise. */
static Theorem graph_extensionality_derive(const Symbol *v) {
  Symbol a=v[0],b=v[1],values=all_in(fun_domain(a),eq_value(fun_apply(ctx_lift(a),context.Bvar0),fun_apply(ctx_lift(b),context.Bvar0)));
  Symbol guard=and(and(fun_function(a),fun_function(b)),and(eq_value(fun_domain(a),fun_domain(b)),values));
  Theorem given=logic_assume(guard),functions=logic_and_left(given),rest=logic_and_right(given),domains=logic_and_left(rest),all=logic_and_right(rest),subsets[2];
  for(unsigned side=0;side<2;++side){
    Symbol from=side?b:a,to=side?a:b,e=set_subset_witness(from,to),x=p0(e),g=and(guard,set_in(e,from));
    Theorem member=logic_and_right(logic_assume(g)),ff=logic_weaken(g,side?logic_and_right(functions):logic_and_left(functions)),ft=logic_weaken(g,side?logic_and_left(functions):logic_and_right(functions));
    Theorem dm=fun_projection_member(from,e,false,member),de=logic_weaken(g,side?logic_eq_symmetry(domains):domains);
    Theorem dt=logic_eq_rewrite(dm,logic_eq_argument(sets.In,de,x,true));
    Theorem value=fol_apply_bounded(fol_all_eliminate(logic_weaken(g,all),x),side?dt:dm,NULL);if(side)value=logic_eq_symmetry(value);
    value=fol_align_conclusion(value,eq_value(fun_apply(from,x),fun_apply(to,x)));
    Theorem shape=graph_compose(bool_implications_conjoin(ff,member),fun_edge_description(from,e));
    Theorem pairEq=logic_eq_argument(boolean.Pair,value,x,true);shape=fol_align_conclusion(shape,eq_value(e,pair(x,fun_apply(from,x))));shape=logic_eq_transitive(shape,pairEq);
    Theorem target=graph_compose(bool_implications_conjoin(ft,dt),fun_apply_edge(to,x));
    target=logic_eq_rewrite(target,logic_eq_argument(sets.In,logic_eq_symmetry(shape),to,false));
    subsets[side]=set_subset_intro(from,to,logic_curry(target));
  }
  return logic_rewrite(bool_implications_conjoin(subsets[0],subsets[1]),set_extensionality(a,b));
}
Theorem fun_extensionality(Symbol a,Symbol b) {
  static const ProofRecipe recipe={.library=true,.name="graph extensionality.v1",.arity=2,.derive_many=graph_extensionality_derive};
  Symbol v[]={a,b};return proof_recipe_apply_many(&recipe,v);
}

/* The value at a singleton domain completely specifies this function. */
static Theorem graph_singleton_derive(Symbol op,Symbol a,Symbol body,Symbol unused) {
  (void)unused;
  Symbol domain=set_singleton(a),entries=pair(context.Bvar0,body),graph=term(op,domain,body);
  FolFold raw;fol_unfold_begin(&raw,op);
  Theorem t=fol_equal(graph,set_image(domain,entries));
  t=proof_trans(t,set_image_singleton(a,entries));
  t=proof_trans(t,proof_diagonal_congruence(sets.Singleton,fol_value(a,entries)));
  fol_fold_end(&raw);return t;
}
Theorem fun_graph_singleton(DefinitionState *s,Symbol a,Symbol body) {
  const ProofRecipe r={.library=true,.name="functionGraph singleton evaluation.v1",.arity=2,.equation=true,.parameter=function_graph_operator(s),.derive_for=graph_singleton_derive};
  return proof_recipe_apply(&r,a,body,Y);
}

/* Choose one endpoint of each unordered two-cycle.  This is an internal
 * expression constructor, like fun_restrict; no new opaque symbols or assumptions. */
static Symbol involution_choice(Symbol g,Symbol x) {
  return set_nonempty_witness(set_upair(x,fun_apply(g,x)));
}
Symbol fun_involution_half(Symbol g) {
  Symbol b=context.Bvar0;
  return set_select(fun_domain(g),eq_value(b,involution_choice(ctx_lift(g),b)));
}
Symbol fun_involution_condition(Symbol g) {
  Symbol b=context.Bvar0,lg=ctx_lift(g),v=fun_apply(lg,b);
  return all_in(fun_domain(g),and(set_in(v,ctx_lift(fun_domain(g))),
    and(eq_value(fun_apply(lg,v),b),unary(boolean.Not,eq_value(v,b)))));
}
static Theorem involution_at(Theorem law,Theorem member,Symbol g,Symbol x) {
  Theorem t=fol_apply_bounded(fol_all_eliminate(logic_weaken(get_thm(member)->x,law),x),member,NULL);
  Symbol v=fun_apply(g,x);
  return fol_align_conclusion(t,and(set_in(v,fun_domain(g)),
    and(eq_value(fun_apply(g,v),x),unary(boolean.Not,eq_value(v,x)))));
}
static Theorem involution_injective_derive(const Symbol *v) {
  Symbol g=v[0],guard=and(fun_function(g),fun_involution_condition(g));
  Theorem function=logic_and_left(logic_assume(guard)),law=logic_and_right(logic_assume(guard));
  Symbol uq=unique(g,true),w=fol_witness(uq,false),p=p0(w),q=p1(w);
  Symbol h=and(and(guard,and(set_in(p,g),set_in(q,g))),eq_value(p1(p),p1(q)));
  Theorem values[2],twice[2];Symbol edges[]={p,q};
  for(unsigned i=0;i<2;++i) {
    Symbol e=edges[i],x=p0(e);
    Theorem member=logic_extract(h,set_in(e,g));
    Theorem shape=graph_compose(bool_implications_conjoin(logic_weaken(h,function),member),fun_edge_description(g,e));
    values[i]=fol_align_conclusion(fol_object_congruence(shape,p1(context.Bvar0)),eq_value(p1(e),fun_apply(g,x)));
    Theorem domain=fun_projection_member(g,e,false,member);
    twice[i]=logic_and_left(logic_and_right(involution_at(law,domain,g,x)));
  }
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(values[0]),logic_extract(h,eq_value(p1(p),p1(q)))),values[1]);
  same=fol_object_congruence(same,fun_apply(ctx_lift(g),context.Bvar0));
  same=fol_align_conclusion(same,eq_value(fun_apply(g,fun_apply(g,p0(p))),fun_apply(g,fun_apply(g,p0(q)))));
  same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(twice[0]),same),twice[1]);
  Theorem injectivity=fol_all_intro(uq,logic_curry(logic_curry(same)));
  Theorem conditions=bool_implications_conjoin(logic_and_left(function),bool_implications_conjoin(logic_and_right(function),injectivity));
  return fol_rewrite_reverse(conditions,fun_injective_criteria(g));
}
Theorem fun_involution_injective(Symbol g) {
  static const ProofRecipe r={.library=true,.name="fixed point free involution injective.v1",.arity=1,.derive_many=involution_injective_derive};
  Symbol v[]={g};return proof_recipe_apply_many(&r,v);
}
static Theorem involution_half_membership(Symbol g,Symbol x) {
  Symbol d=fun_domain(g),b=context.Bvar0,p=eq_value(b,involution_choice(ctx_lift(g),b));
  Theorem t=proof_trans(set_select_membership(x,d,p),proof_congruence(boolean.And,proof_refl(set_in(x,d)),fol_evaluate(x,p)));
  return proof_trans(t,fol_equal(get_thm(t)->f,and(set_in(x,d),eq_value(x,involution_choice(g,x)))));
}
/* Membership simplifies to the chosen-endpoint test on the domain. */
static Theorem involution_half_value(Symbol g,Symbol x,Theorem member) {
  Symbol h=get_thm(member)->x,a=fun_involution_half(g),cx=eq_value(x,involution_choice(g,x));
  Symbol forward=and(h,set_in(x,a)),backward=and(h,cx);
  Theorem f=logic_and_right(logic_rewrite(logic_and_right(logic_assume(forward)),involution_half_membership(g,x)));
  Theorem b=logic_rewrite_reverse(bool_implications_conjoin(logic_weaken(backward,member),logic_and_right(logic_assume(backward))),involution_half_membership(g,x));
  return logic_equivalence(logic_curry(f),logic_curry(b));
}
/* For a domain point, membership in the chosen half reverses at its mate. */
static Theorem involution_half_flip_derive(const Symbol *v) {
  Symbol g=v[0],x=v[1],d=fun_domain(g),y=fun_apply(g,x),c=involution_choice(g,x);
  Symbol guard=and(fun_involution_condition(g),set_in(x,d));
  Theorem given=logic_assume(guard),member=logic_and_right(given);
  Theorem point=involution_at(logic_and_left(given),member,g,x);
  Theorem twice=logic_and_left(logic_and_right(point)),different=logic_and_right(logic_and_right(point));
  Theorem pairs=fol_object_congruence(twice,set_upair(ctx_lift(y),context.Bvar0));
  pairs=fol_align_conclusion(pairs,eq_value(set_upair(y,fun_apply(g,y)),set_upair(y,x)));
  pairs=logic_eq_transitive(pairs,logic_from_truth(guard,proof_equation(eq_introduce(set_upair_commutative(y,x)))));
  Theorem choice=fol_object_congruence(pairs,set_nonempty_witness(context.Bvar0));
  choice=fol_align_conclusion(choice,eq_value(involution_choice(g,y),c));
  Symbol pairXY=set_upair(x,y);
  Theorem first=logic_rewrite_reverse(logic_or_intro(refl(guard,x),eq_value(x,y),false),set_upair_membership(x,x,y));
  Theorem exists=set_member_nonempty(pairXY,x,first);
  Theorem chosen=graph_compose(exists,set_nonempty_member(pairXY));
  Theorem options=logic_rewrite(chosen,set_upair_membership(c,x,y));
  options=logic_rewrite(options,proof_congruence(boolean.Or,eq_symmetric_values(c,x),eq_symmetric_values(c,y)));
  Symbol cx=eq_value(x,c),cy=eq_value(y,c),h=and(guard,cx);
  Theorem change=logic_eq_argument(equality_axioms.Eq,logic_and_right(logic_assume(h)),y,true);
  Theorem forward=logic_eq_rewrite(logic_weaken(h,different),logic_eq_congruence(boolean.Not,change,change));
  h=and(guard,unary(boolean.Not,cy));
  Theorem opts=logic_weaken(h,options);
  Symbol firstCase=and(h,cx),secondCase=and(h,cy);
  Theorem no=logic_contradiction(logic_and_right(logic_assume(secondCase)),logic_extract(secondCase,unary(boolean.Not,cy)),cx);
  Theorem backward=logic_or_cases(opts,logic_and_right(logic_assume(firstCase)),no);
  Theorem exclusive=logic_equivalence(logic_curry(forward),logic_curry(backward));
  Theorem left=involution_half_value(g,x,member),right=involution_half_value(g,y,logic_and_left(point));
  right=logic_eq_transitive(right,logic_eq_argument(equality_axioms.Eq,choice,y,true));
  right=logic_eq_congruence(boolean.Not,right,right);
  return logic_eq_transitive(logic_eq_transitive(left,exclusive),logic_eq_symmetry(right));
}
Theorem fun_involution_half_flip(Symbol g,Symbol x) {
  static const ProofRecipe r={.library=true,.name="involution chosen half reverses.v1",.arity=2,.derive_many=involution_half_flip_derive};
  Symbol v[]={g,x};return proof_recipe_apply_many(&r,v);
}
/* The restriction to the chosen half is a bijection onto its complement. */
static Theorem involution_halves_derive(const Symbol *v) {
  Symbol g=v[0],d=fun_domain(g),a=fun_involution_half(g),b=set_difference(d,a),r=fun_restrict(g,a);
  Symbol guard=and(fun_function(g),fun_involution_condition(g));
  Theorem given=logic_assume(guard),function=logic_and_left(given),law=logic_and_right(given);
  Theorem subset=logic_from_truth(guard,proof_equation(set_select_subset(d,eq_value(context.Bvar0,involution_choice(ctx_lift(g),context.Bvar0)))));
  Theorem domain=graph_compose(subset,fun_restrict_domain_exact(g,a));
  Theorem injective=graph_compose(fun_involution_injective(g),fun_restrict_injective(g,a));
  Theorem restricted=graph_compose(function,fun_restrict_function(g,a));
  Symbol every=all_in(fun_domain(r),set_in(fun_apply(ctx_lift(r),context.Bvar0),ctx_lift(b)));
  Symbol x=fol_witness(every,false),h=and(guard,set_in(x,fun_domain(r))),y=fun_apply(g,x);
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),fun_restrict_domain_membership(g,a,x));
  Theorem point=involution_at(law,logic_and_left(parts),g,x);
  Theorem flip=graph_compose(bool_implications_conjoin(logic_weaken(h,law),logic_and_left(parts)),fun_involution_half_flip(g,x));
  Theorem absent=logic_eq_rewrite(logic_and_right(parts),flip);
  Theorem target=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(point),absent),set_difference_membership(y,d,a));
  Theorem value=graph_compose(bool_implications_conjoin(logic_weaken(h,function),parts),fun_restrict_value(g,a,x));
  target=logic_eq_rewrite(target,logic_eq_argument(sets.In,logic_eq_symmetry(value),b,false));
  Theorem all=fol_all_intro(every,logic_curry(target));
  Theorem forward=graph_compose(bool_implications_conjoin(restricted,all),fun_range_subset(r,b));
  forward=fol_align_conclusion(forward,set_subset(fun_image(r),b));
  x=set_subset_witness(b,fun_image(r));h=and(guard,set_in(x,b));y=fun_apply(g,x);
  parts=logic_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,d,a));
  point=involution_at(law,logic_and_left(parts),g,x);
  flip=graph_compose(bool_implications_conjoin(logic_weaken(h,law),logic_and_left(parts)),fun_involution_half_flip(g,x));
  flip=logic_eq_congruence(boolean.Not,flip,flip);
  Theorem inHalf=logic_eq_rewrite(logic_and_right(parts),flip);
  inHalf=logic_rewrite(inHalf,proof_equation_symm(proof_instantiate(boolean.involution,set_in(y,a),Y)));
  Theorem inDomain=logic_rewrite_reverse(bool_implications_conjoin(logic_and_left(point),inHalf),fun_restrict_domain_membership(g,a,y));
  Theorem range=graph_compose(bool_implications_conjoin(logic_weaken(h,restricted),inDomain),fun_apply_range(r,y));
  value=graph_compose(bool_implications_conjoin(logic_weaken(h,function),bool_implications_conjoin(logic_and_left(point),inHalf)),fun_restrict_value(g,a,y));
  value=logic_eq_transitive(value,logic_and_left(logic_and_right(point)));
  range=logic_eq_rewrite(range,logic_eq_argument(sets.In,value,fun_image(r),false));
  Theorem backward=set_subset_intro(b,fun_image(r),logic_curry(range));
  Theorem image=logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(fun_image(r),b));
  return bool_implications_conjoin(injective,bool_implications_conjoin(domain,image));
}
Theorem fun_involution_halves(Symbol g) {
  static const ProofRecipe r={.library=true,.name="involution equal halves.v1",.arity=1,.derive_many=involution_halves_derive};
  Symbol v[]={g};return proof_recipe_apply_many(&r,v);
}

/* Distinguishing the endpoints depends only on the unordered edge, even when
 * the graph used for evaluation is malformed (application remains total). */
static Theorem upair_distinct_derive(const Symbol*v){
 Symbol f=v[0],a=v[1],b=v[2],u=v[3],w=v[4],source=set_upair(a,b),target=set_upair(u,w),
  different=unary(boolean.Not,eq_value(fun_apply(f,a),fun_apply(f,b))),same=eq_value(source,target),
  conclusion=eq_value(fun_apply(f,u),fun_apply(f,w)),g=and(same,different),h=and(g,conclusion),points[]={u,w},ends[]={a,b};
 Theorem cases[2];
 for(unsigned k=0;k<2;++k){
  Theorem in=logic_from_truth(h,proof_equation(eq_reflexive(ends[k])));
  in=logic_or_intro(in,eq_value(ends[k],ends[!k]),k!=0);
  in=logic_rewrite_reverse(in,set_upair_membership(ends[k],a,b));
  Theorem change=fol_object_congruence(logic_extract(h,same),set_in(ctx_lift(ends[k]),context.Bvar0));
  cases[k]=logic_rewrite(logic_eq_rewrite(in,change),set_upair_membership(ends[k],u,w));
 }
 Theorem outer[2];
 for(unsigned i=0;i<2;++i){Symbol first=and(h,eq_value(a,points[i]));Theorem inner[2];
  for(unsigned j=0;j<2;++j){Symbol local=and(first,eq_value(b,points[j]));
   Theorem left=fol_object_congruence(logic_extract(local,eq_value(a,points[i])),fun_apply(ctx_lift(f),context.Bvar0));
   Theorem right=fol_object_congruence(logic_and_right(logic_assume(local)),fun_apply(ctx_lift(f),context.Bvar0));
   left=fol_align_conclusion(left,eq_value(fun_apply(f,a),fun_apply(f,points[i])));
   right=fol_align_conclusion(right,eq_value(fun_apply(f,b),fun_apply(f,points[j])));
   if(i!=j){Theorem middle=logic_extract(local,conclusion);if(i)middle=logic_eq_symmetry(middle);left=logic_eq_transitive(left,middle);}
   Theorem equal=logic_eq_transitive(left,logic_eq_symmetry(right));
   inner[j]=logic_contradiction(equal,logic_extract(local,different),boolean.False);
  }
  outer[i]=logic_or_cases(logic_weaken(first,cases[1]),inner[0],inner[1]);
 }
 Theorem result=logic_curry(logic_or_cases(cases[0],outer[0],outer[1]));
 return logic_rewrite(result,boolean_equation(implies(conclusion,boolean.False),unary(boolean.Not,conclusion),1,&conclusion));
}
Theorem fun_upair_distinct(Symbol f,Symbol a,Symbol b,Symbol u,Symbol v){
 static const ProofRecipe r={.library=true,.name="function inequality on an unordered edge.v1",.arity=5,.derive_many=upair_distinct_derive};
 Symbol args[]={f,a,b,u,v};return proof_recipe_apply_many(&r,args);
}

Theorem fun_range_witness(Symbol f,Symbol value,Theorem function,Theorem member,Symbol *index){
 Theorem law=fun_range_evaluation(f),values=graph_compose(function,law);
 values=fol_align_conclusion(values,eq_value(fun_image(f),set_image(fun_domain(f),fun_apply(ctx_lift(f),context.Bvar0))));
 member=fol_align_conclusion(member,set_in(value,fun_image(f)));
 member=logic_eq_rewrite(member,fol_object_congruence(values,set_in(ctx_lift(value),context.Bvar0)));
 member=fol_rewrite(member,set_image_membership(value,fun_domain(f),fun_apply(ctx_lift(f),context.Bvar0)));
 *index=fol_witness(get_thm(member)->y,true);
 return fol_exists_eliminate(member);
}

/* Relabel an endomap through a partial bijection.  The native representation
 * is an image graph, so all ordinary graph constructors remain reusable. */
static Symbol conjugate_body(Symbol f,Symbol g) {
  Symbol b=context.Bvar0;
  return fun_apply(ctx_lift(f),fun_apply(ctx_lift(g),fun_apply(ctx_lift(fun_inverse(f)),b)));
}
Symbol fun_conjugate(Symbol f,Symbol g) {
  return set_image(fun_image(f),pair(context.Bvar0,conjugate_body(f,g)));
}
Theorem fun_conjugate_function(Symbol f,Symbol g) {
  return fun_image_function(fun_image(f),conjugate_body(f,g));
}
Theorem fun_conjugate_domain(Symbol f,Symbol g) {
  return fun_image_domain(fun_image(f),conjugate_body(f,g));
}
static Theorem conjugate_value_derive(const Symbol *v) {
  Symbol f=v[0],g=v[1],x=v[2],guard=and(fun_injective(f),set_in(x,fun_domain(f)));
  Theorem given=logic_assume(guard),inj=logic_and_left(given),member=logic_and_right(given);
  Theorem range=graph_compose(bool_implications_conjoin(logic_and_left(inj),member),fun_apply_range(f,x));
  Symbol fx=fun_apply(f,x),body=conjugate_body(f,g);
  Theorem value=graph_compose(range,fun_image_value(fun_image(f),body,fx));
  Theorem evaluated=fol_value(fx,body);
  value=logic_rewrite(value,proof_congruence(equality_axioms.Eq,proof_refl(fun_apply(fun_conjugate(f,g),fx)),evaluated));
  Theorem inverse=graph_compose(given,fun_inverse_value(f,x));
  Symbol result=fun_apply(ctx_lift(f),fun_apply(ctx_lift(g),context.Bvar0));
  Theorem transported=fol_object_congruence(inverse,result);
  Symbol middle=fun_apply(f,fun_apply(g,fun_apply(fun_inverse(f),fx)));
  value=fol_align_conclusion(value,eq_value(fun_apply(fun_conjugate(f,g),fx),middle));
  transported=fol_align_conclusion(transported,eq_value(middle,fun_apply(f,fun_apply(g,x))));
  return logic_eq_transitive(value,transported);
}
Theorem fun_conjugate_value(Symbol f,Symbol g,Symbol x) {
  static const ProofRecipe r={.library=true,.name="function conjugate value.v1",.arity=3,.derive_many=conjugate_value_derive};
  Symbol v[]={f,g,x};return proof_recipe_apply_many(&r,v);
}

static Theorem conjugate_application_congruence(Theorem equality,Symbol f,Symbol a,Symbol b) {
  return fol_align_conclusion(fol_object_congruence(equality,fun_apply(ctx_lift(f),context.Bvar0)),
    eq_value(fun_apply(f,a),fun_apply(f,b)));
}

static Theorem inverse_readback_derive(const Symbol *v) {
  Symbol f=v[0],x=v[1],inv=fun_inverse(f),preimage=fun_apply(inv,x);
  Symbol guard=and(fun_injective(f),set_in(x,fun_image(f)));
  Theorem given=logic_assume(guard),inj=logic_and_left(given);
  Theorem projections=logic_from_truth(guard,fun_inverse_projections(f));
  Theorem member=fol_align_conclusion(logic_and_right(given),set_in(x,fun_image(f)));
  member=logic_eq_rewrite(member,logic_eq_argument(sets.In,logic_eq_symmetry(logic_and_left(projections)),x,true));
  Theorem range=graph_compose(bool_implications_conjoin(logic_and_right(inj),member),fun_apply_range(inv,x));
  range=fol_align_conclusion(range,set_in(preimage,fun_image(inv)));
  range=logic_eq_rewrite(range,logic_eq_argument(sets.In,logic_and_right(projections),preimage,true));
  Theorem inverse=graph_compose(inj,fun_inverse_injective(f));
  Theorem value=graph_compose(bool_implications_conjoin(inverse,member),fun_inverse_value(inv,x));
  Symbol twice=fun_inverse(inv);
  value=fol_align_conclusion(value,eq_value(fun_apply(twice,preimage),x));
  Theorem involution=graph_compose(logic_and_left(logic_and_left(inj)),fun_inverse_involution(f));
  involution=fol_align_conclusion(involution,eq_value(twice,f));
  Theorem change=fol_object_congruence(involution,fun_apply(context.Bvar0,ctx_lift(preimage)));
  value=logic_eq_transitive(logic_eq_symmetry(fol_align_conclusion(change,
    eq_value(fun_apply(twice,preimage),fun_apply(f,preimage)))),value);
  return bool_implications_conjoin(range,value);
}

Theorem fun_inverse_readback(Symbol f,Symbol x) {
  static const ProofRecipe r={.library=true,.name="injective inverse readback.v1",.arity=2,.derive_many=inverse_readback_derive};
  Symbol v[]={f,x};return proof_recipe_apply_many(&r,v);
}

static Theorem injective_image_membership_derive(const Symbol *v){
  Symbol h=v[0],a=v[1],x=v[2],domain=fun_domain(h),hx=fun_apply(h,x);
  Symbol body=fun_apply(ctx_lift(h),context.Bvar0),image=set_image(a,body);
  Symbol old=set_in(x,a),newMember=set_in(hx,image);
  Symbol guard=and(fun_injective(h),and(set_subset(a,domain),set_in(x,domain)));
  Theorem membership=set_image_membership(hx,a,body);
  Symbol local=and(guard,old);
  Theorem witness=bool_implications_conjoin(logic_and_right(logic_assume(local)),refl(local,hx));
  Theorem forward=fol_exists_intro(get_thm(membership)->f,x,witness);
  forward=logic_rewrite_reverse(forward,membership);
  local=and(guard,newMember);
  Theorem exists=logic_rewrite(logic_and_right(logic_assume(local)),membership);
  Symbol y=fol_witness(get_thm(exists)->y,true);
  Theorem found=fol_align_conclusion(fol_exists_eliminate(exists),
    and(set_in(y,a),eq_value(hx,fun_apply(h,y))));
  Theorem subset=logic_extract(local,set_subset(a,domain)),law=set_subset_eliminate(y,a,domain);
  Theorem yDomain=logic_apply(graph_compose(subset,law),logic_and_left(found));
  Theorem input=bool_implications_conjoin(logic_extract(local,fun_injective(h)),
    bool_implications_conjoin(bool_implications_conjoin(logic_extract(local,set_in(x,domain)),yDomain),logic_and_right(found)));
  Theorem same=graph_compose(input,fun_injective_values(h,x,y));
  Theorem backward=logic_eq_rewrite(logic_and_left(found),logic_eq_argument(sets.In,logic_eq_symmetry(same),a,false));
  return logic_equivalence(logic_curry(backward),logic_curry(forward));
}

Theorem fun_injective_image_membership(Symbol h,Symbol a,Symbol x){
  static const ProofRecipe r={.library=true,.name="injective image membership.v1",.arity=3,
    .derive_many=injective_image_membership_derive};
  Symbol v[]={h,a,x};return proof_recipe_apply_many(&r,v);
}

/* At a target dart y, calculate the conjugate using the source dart
 * supplied by the inverse graph. */
static Theorem conjugate_at_preimage(Symbol f,Symbol p,Symbol y,Theorem injective,
    Theorem preimage) {
  Symbol x=fun_apply(fun_inverse(f),y),c=fun_conjugate(f,p),fx=fun_apply(f,x);
  Theorem at=graph_compose(bool_implications_conjoin(injective,logic_and_left(preimage)),
    fun_conjugate_value(f,p,x));
  at=fol_align_conclusion(at,eq_value(fun_apply(c,fx),fun_apply(f,fun_apply(p,x))));
  Theorem start=conjugate_application_congruence(logic_eq_symmetry(logic_and_right(preimage)),c,y,fx);
  return logic_eq_transitive(start,at);
}

static Theorem transport_membership(Theorem member,Theorem sets_equal,Symbol x) {
  Symbol guard=get_thm(member)->x;
  Theorem equality=logic_eq_argument(sets.In,logic_weaken(guard,sets_equal),x,true);
  return fol_eq_rewrite_bounded(member,equality,NULL);
}

static Theorem conjugate_permutation_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol f=v[0],p=v[1],c=fun_conjugate(f,p),d=fun_domain(f),r=fun_image(f);
  Symbol pd=fun_domain(p),pr=fun_image(p),cd=fun_domain(c),cr=fun_image(c);
  Symbol guard=and(fun_injective(f),and(fun_injective(p),and(eq_value(pd,d),eq_value(pr,d))));
  Theorem given=logic_assume(guard),fi=logic_and_left(given),rest=logic_and_right(given);
  Theorem pi=logic_and_left(rest),domains=logic_and_left(logic_and_right(rest));
  Theorem images=logic_and_right(logic_and_right(rest));
  Theorem domain=fol_align_conclusion(logic_from_truth(guard,fun_conjugate_domain(f,p)),eq_value(cd,r));
  Theorem function=fol_align_conclusion(logic_from_truth(guard,fun_conjugate_function(f,p)),fun_function(c));

  Symbol injectivity=fun_value_injectivity(c),w=fol_witness(injectivity,false);
  Symbol y[]={p0(w),p1(w)},x[2],px[2];
  Symbol members=and(set_in(y[0],cd),set_in(y[1],cd));
  Symbol agreement=eq_value(fun_apply(c,y[0]),fun_apply(c,y[1]));
  Symbol local=and(and(guard,members),agreement);
  Theorem at[2],preimage[2],inP[2],inF[2],fInj=logic_weaken(local,fi),pInj=logic_weaken(local,pi);
  for(unsigned i=0;i<2;++i){
    x[i]=fun_apply(fun_inverse(f),y[i]);px[i]=fun_apply(p,x[i]);
    Theorem member=transport_membership(logic_extract(local,set_in(y[i],cd)),domain,y[i]);
    preimage[i]=graph_compose(bool_implications_conjoin(fInj,member),fun_inverse_readback(f,y[i]));
    at[i]=conjugate_at_preimage(f,p,y[i],fInj,preimage[i]);
    inP[i]=transport_membership(logic_and_left(preimage[i]),logic_eq_symmetry(domains),x[i]);
    Theorem range=graph_compose(bool_implications_conjoin(logic_and_left(pInj),inP[i]),fun_apply_range(p,x[i]));
    inF[i]=transport_membership(range,images,px[i]);
  }
  Theorem equal=logic_eq_transitive(logic_eq_symmetry(at[0]),logic_extract(local,agreement));
  equal=logic_eq_transitive(equal,at[1]);
  equal=graph_compose(bool_implications_conjoin(fInj,
    bool_implications_conjoin(bool_implications_conjoin(inF[0],inF[1]),equal)),fun_injective_values(f,px[0],px[1]));
  equal=graph_compose(bool_implications_conjoin(pInj,
    bool_implications_conjoin(bool_implications_conjoin(inP[0],inP[1]),equal)),fun_injective_values(p,x[0],x[1]));
  equal=conjugate_application_congruence(equal,f,x[0],x[1]);
  equal=logic_eq_transitive(logic_eq_symmetry(logic_and_right(preimage[0])),equal);
  equal=logic_eq_transitive(equal,logic_and_right(preimage[1]));
  Theorem all=fol_all_intro(injectivity,logic_curry(logic_curry(equal)));
  Theorem injective=graph_compose(bool_implications_conjoin(function,all),fun_injective_from_values(c));

  Symbol closed=all_in(cd,set_in(fun_apply(ctx_lift(c),context.Bvar0),ctx_lift(r)));
  Symbol z=fol_witness(closed,false),a=fun_apply(fun_inverse(f),z),pa=fun_apply(p,a);
  local=and(guard,set_in(z,cd));fInj=logic_weaken(local,fi);
  Theorem member=transport_membership(logic_and_right(logic_assume(local)),domain,z);
  Theorem back=graph_compose(bool_implications_conjoin(fInj,member),fun_inverse_readback(f,z));
  Theorem value=conjugate_at_preimage(f,p,z,fInj,back);
  Theorem inDomain=transport_membership(logic_and_left(back),logic_eq_symmetry(domains),a);
  Theorem range=graph_compose(bool_implications_conjoin(logic_and_left(logic_weaken(local,pi)),inDomain),fun_apply_range(p,a));
  range=transport_membership(range,images,pa);
  range=graph_compose(bool_implications_conjoin(logic_and_left(fInj),range),fun_apply_range(f,pa));
  range=fol_eq_rewrite_bounded(range,logic_eq_argument(sets.In,logic_eq_symmetry(value),r,false),NULL);
  all=fol_all_intro(closed,logic_curry(range));
  Theorem forward=graph_compose(bool_implications_conjoin(function,all),fun_range_subset(c,r));

  z=set_subset_witness(r,cr);a=fun_apply(fun_inverse(f),z);
  local=and(guard,set_in(z,r));fInj=logic_weaken(local,fi);
  back=graph_compose(bool_implications_conjoin(fInj,logic_and_right(logic_assume(local))),fun_inverse_readback(f,z));
  Theorem inImage=transport_membership(logic_and_left(back),logic_eq_symmetry(images),a);
  Theorem pBack=graph_compose(bool_implications_conjoin(logic_weaken(local,pi),inImage),fun_inverse_readback(p,a));
  Symbol input=fun_apply(fun_inverse(p),a),fInput=fun_apply(f,input);
  inDomain=transport_membership(logic_and_left(pBack),domains,input);
  member=graph_compose(bool_implications_conjoin(logic_and_left(fInj),inDomain),fun_apply_range(f,input));
  member=transport_membership(member,logic_eq_symmetry(domain),fInput);
  range=graph_compose(bool_implications_conjoin(logic_weaken(local,function),member),fun_apply_range(c,fInput));
  value=graph_compose(bool_implications_conjoin(fInj,inDomain),fun_conjugate_value(f,p,input));
  value=fol_align_conclusion(value,eq_value(fun_apply(c,fInput),fun_apply(f,fun_apply(p,input))));
  equal=conjugate_application_congruence(logic_and_right(pBack),f,fun_apply(p,input),a);
  value=logic_eq_transitive(logic_eq_transitive(value,equal),logic_and_right(back));
  range=fol_eq_rewrite_bounded(range,logic_eq_argument(sets.In,value,cr,false),NULL);
  Theorem backward=set_subset_intro(r,cr,logic_curry(range));
  Theorem image=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(cr,r));
  return theory_scratch_return(mark,bool_implications_conjoin(injective,image));
}

Theorem fun_conjugate_permutation(Symbol f,Symbol p) {
  static const ProofRecipe r={.library=true,.name="function conjugate permutation.v1",.arity=2,.derive_many=conjugate_permutation_derive};
  Symbol v[]={f,p};return proof_recipe_apply_many(&r,v);
}

static Theorem conjugate_round_trip_derive(const Symbol *v) {
  Symbol f=v[0],m=v[1],inv=fun_inverse(f),forward=fun_conjugate(f,m),back=fun_conjugate(inv,forward);
  Symbol guard=and(fun_injective(f),and(fun_function(m),and(eq_value(fun_domain(m),fun_domain(f)),set_subset(fun_image(m),fun_domain(f)))));
  Theorem given=logic_assume(guard),inj=logic_and_left(given),rest=logic_and_right(given),mf=logic_and_left(rest);
  Theorem domain=logic_and_left(logic_and_right(rest)),range=logic_and_right(logic_and_right(rest));
  Theorem inverse=logic_from_truth(guard,fun_inverse_projections(f));
  Theorem invInj=graph_compose(inj,fun_inverse_injective(f));
  Theorem backDomain=fol_align_conclusion(logic_from_truth(guard,fun_conjugate_domain(inv,forward)),eq_value(fun_domain(back),fun_image(inv)));
  backDomain=logic_eq_transitive(backDomain,logic_and_right(inverse));
  Theorem sameDomain=logic_eq_transitive(backDomain,logic_eq_symmetry(domain));
  Theorem backFunction=fol_align_conclusion(logic_from_truth(guard,fun_conjugate_function(inv,forward)),fun_function(back));
  Symbol all=all_in(fun_domain(back),eq_value(fun_apply(ctx_lift(back),context.Bvar0),fun_apply(ctx_lift(m),context.Bvar0)));
  Symbol x=fol_witness(all,false),h=and(guard,set_in(x,fun_domain(back))),fx=fun_apply(f,x),mx=fun_apply(m,x);
  Theorem xm=logic_eq_rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,logic_weaken(h,sameDomain),x,true));
  Theorem xf=logic_eq_rewrite(xm,logic_eq_argument(sets.In,logic_weaken(h,domain),x,true));
  Theorem fxIn=graph_compose(bool_implications_conjoin(logic_and_left(logic_weaken(h,inj)),xf),fun_apply_range(f,x));
  fxIn=logic_eq_rewrite(fxIn,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(h,logic_and_left(inverse))),fx,true));
  Theorem mxIn=graph_compose(bool_implications_conjoin(logic_weaken(h,mf),xm),fun_apply_range(m,x));
  mxIn=logic_apply(graph_compose(logic_weaken(h,range),set_subset_eliminate(mx,fun_image(m),fun_domain(f))),mxIn);
  Theorem undo=graph_compose(bool_implications_conjoin(logic_weaken(h,inj),xf),fun_inverse_value(f,x));
  undo=fol_align_conclusion(undo,eq_value(fun_apply(inv,fx),x));
  Theorem at=graph_compose(bool_implications_conjoin(logic_weaken(h,invInj),fxIn),fun_conjugate_value(inv,forward,fx));
  at=fol_align_conclusion(at,eq_value(fun_apply(back,fun_apply(inv,fx)),fun_apply(inv,fun_apply(forward,fx))));
  Theorem begin=conjugate_application_congruence(logic_eq_symmetry(undo),back,x,fun_apply(inv,fx));
  at=logic_eq_transitive(begin,at);
  Theorem fw=graph_compose(bool_implications_conjoin(logic_weaken(h,inj),xf),fun_conjugate_value(f,m,x));
  fw=fol_align_conclusion(fw,eq_value(fun_apply(forward,fx),fun_apply(f,mx)));
  at=logic_eq_transitive(at,conjugate_application_congruence(fw,inv,fun_apply(forward,fx),fun_apply(f,mx)));
  Theorem end=graph_compose(bool_implications_conjoin(logic_weaken(h,inj),mxIn),fun_inverse_value(f,mx));
  end=fol_align_conclusion(end,eq_value(fun_apply(inv,fun_apply(f,mx)),mx));
  Theorem points=fol_all_intro(all,logic_curry(logic_eq_transitive(at,end)));
  return graph_compose(bool_implications_conjoin(bool_implications_conjoin(backFunction,mf),
    bool_implications_conjoin(sameDomain,points)),fun_extensionality(back,m));
}
Theorem fun_conjugate_round_trip(Symbol f,Symbol m) {
  static const ProofRecipe r={.library=true,.name="function conjugation round trip.v1",.arity=2,.derive_many=conjugate_round_trip_derive};
  Symbol v[]={f,m};return proof_recipe_apply_many(&r,v);
}
static Theorem conjugate_image_round_trip_derive(const Symbol *v) {
  Symbol f=v[0],m=v[1],inv=fun_inverse(f),inner=fun_conjugate(inv,m);
  Symbol guard=and(fun_injective(f),and(fun_function(m),and(eq_value(fun_domain(m),fun_image(f)),set_subset(fun_image(m),fun_image(f)))));
  Theorem given=logic_assume(guard),inj=logic_and_left(given),rest=logic_and_right(given),mf=logic_and_left(rest);
  Theorem domain=logic_and_left(logic_and_right(rest)),range=logic_and_right(logic_and_right(rest));
  Theorem inverse=logic_from_truth(guard,fun_inverse_projections(f));
  Theorem d=logic_and_left(inverse);
  domain=logic_eq_transitive(domain,logic_eq_symmetry(d));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(d),set_subset(ctx_lift(fun_image(m)),context.Bvar0));
  changed=fol_align_conclusion(changed,eq_value(set_subset(fun_image(m),fun_image(f)),set_subset(fun_image(m),fun_domain(inv))));
  range=logic_eq_rewrite(range,changed);
  Theorem invInj=graph_compose(inj,fun_inverse_injective(f));
  Theorem result=graph_compose(bool_implications_conjoin(invInj,bool_implications_conjoin(mf,bool_implications_conjoin(domain,range))),fun_conjugate_round_trip(inv,m));
  Symbol twice=fun_inverse(inv),back=fun_conjugate(twice,inner);
  result=fol_align_conclusion(result,eq_value(back,m));
  Theorem involution=graph_compose(logic_and_left(logic_and_left(inj)),fun_inverse_involution(f));
  changed=fol_object_congruence(involution,fun_conjugate(context.Bvar0,ctx_lift(inner)));
  changed=fol_align_conclusion(changed,eq_value(back,fun_conjugate(f,inner)));
  return logic_eq_transitive(logic_eq_symmetry(changed),result);
}
Theorem fun_conjugate_image_round_trip(Symbol f,Symbol m) {
  static const ProofRecipe r={.library=true,.name="function conjugation image round trip.v1",.arity=2,.derive_many=conjugate_image_round_trip_derive};
  Symbol v[]={f,m};return proof_recipe_apply_many(&r,v);
}

static Theorem restrict_union_member(Symbol e,void *data) {
  Symbol *v=data,g=v[0],a=v[1],b=v[2],ra=fun_restrict(g,a),rb=fun_restrict(g,b);
  Theorem left=proof_trans(fun_restrict_membership(g,set_union2(a,b),e),
    proof_congruence(boolean.And,proof_refl(set_in(e,g)),set_union2_membership(p0(e),a,b)));
  Theorem right=proof_trans(set_union2_membership(e,ra,rb),
    proof_congruence(boolean.Or,fun_restrict_membership(g,a,e),fun_restrict_membership(g,b,e)));
  Symbol atoms[]={set_in(e,g),set_in(p0(e),a),set_in(p0(e),b)};
  return proof_trans(proof_trans(left,boolean_equation(get_thm(left)->f,get_thm(right)->f,3,atoms)),proof_symm(right));
}
static Theorem restrict_union_derive(const Symbol *v) {
  Symbol args[]={v[0],v[1],v[2]};
  return set_equal_membership(fun_restrict(v[0],set_union2(v[1],v[2])),set_union2(fun_restrict(v[0],v[1]),fun_restrict(v[0],v[2])),restrict_union_member,args);
}
Theorem fun_restrict_union(Symbol g,Symbol a,Symbol b) {
  static const ProofRecipe r={.library=true,.name="graph restriction over union.v1",.arity=3,.equation=true,.derive_many=restrict_union_derive};
  Symbol v[]={g,a,b};return proof_recipe_apply_many(&r,v);
}
static Theorem restrict_full_member(Symbol e,void *data) {
  Symbol g=*(Symbol *)data,member=set_in(e,g),domain=set_in(p0(e),fun_domain(g));
  Theorem inclusion=fun_projection_member(g,e,false,logic_assume(member));
  Theorem absorb=proof_trans(proof_symm(bool_implies_absorption(member,domain)),
    proof_congruence(boolean.And,proof_refl(member),proof_symm(proof_equation(inclusion))));
  absorb=proof_trans(absorb,boolean_equation(and(member,boolean.True),member,1,&member));
  return proof_trans(fun_restrict_membership(g,fun_domain(g),e),absorb);
}
static Theorem restrict_full_derive(const Symbol *v) {
  Symbol g=v[0];return set_equal_membership(fun_restrict(g,fun_domain(g)),g,restrict_full_member,&g);
}
Theorem fun_restrict_full(Symbol g) {
  static const ProofRecipe r={.library=true,.name="graph restriction to full domain.v1",.arity=1,.equation=true,.derive_many=restrict_full_derive};
  Symbol v[]={g};return proof_recipe_apply_many(&r,v);
}
static Theorem restrict_singleton_derive(const Symbol *v) {
  Symbol g=v[0],x=v[1],r=fun_restrict(g,set_singleton(x)),edge=pair(x,fun_apply(g,x)),one=set_singleton(edge);
  Symbol guard=and(fun_function(g),set_in(x,fun_domain(g))),e=set_subset_witness(r,one),h=and(guard,set_in(e,r));
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),fun_restrict_membership(g,set_singleton(x),e));
  Theorem key=logic_rewrite(logic_and_right(parts),set_singleton_membership(p0(e),x));
  Theorem desc=graph_compose(bool_implications_conjoin(logic_extract(h,fun_function(g)),logic_and_left(parts)),fun_edge_description(g,e));
  desc=fol_align_conclusion(desc,eq_value(e,pair(p0(e),fun_apply(g,p0(e)))));
  Theorem value=conjugate_application_congruence(key,g,p0(e),x);
  desc=logic_eq_transitive(desc,logic_eq_congruence(boolean.Pair,key,value));
  Theorem hit=logic_rewrite_reverse(desc,set_singleton_membership(e,edge));
  Theorem forward=set_subset_intro(r,one,logic_curry(hit));
  hit=graph_compose(logic_assume(guard),fun_apply_edge(g,x));
  Theorem keyMember=logic_from_truth(guard,proof_equation(eq_reflexive(x)));
  keyMember=logic_rewrite_reverse(keyMember,set_singleton_membership(x,x));
  Theorem at=fun_restrict_membership(g,set_singleton(x),edge);
  Theorem reduced=proof_trans(at,fol_equal(get_thm(at)->f,and(set_in(edge,g),set_in(x,set_singleton(x)))));
  hit=logic_rewrite_reverse(bool_implications_conjoin(hit,keyMember),reduced);
  Theorem backward=graph_compose(hit,set_singleton_subset_member(edge,r));
  return logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(r,one));
}
Theorem fun_restrict_singleton(Symbol g,Symbol x) {
  static const ProofRecipe r={.library=true,.name="singleton domain restriction.v1",.arity=2,.derive_many=restrict_singleton_derive};
  Symbol v[]={g,x};return proof_recipe_apply_many(&r,v);
}
