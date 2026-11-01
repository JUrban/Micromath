#include "proof-recipes.h"
#include "proof-profile.h"
#include "proving-functions.h"
#include "proving-fol.h"
#include "proving-ite-rewrite.h"

static Symbol and(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol implies(Symbol a, Symbol b) { return term(boolean.Impl,a,b); }
static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair,a,b); }
static Symbol swap(Symbol a) { return pair(p1(a),p0(a)); }
static Symbol all_in(Symbol a, Symbol body) { return quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),body); }
static Symbol shape(Symbol e) { return eq_value(e,pair(p0(e),p1(e))); }
static Symbol unique(Symbol graph, bool injective) {
  Symbol key=injective ? boolean.P1 : boolean.P0, value=injective ? boolean.P0 : boolean.P1;
  Symbol e=p0(context.Bvar0), d=p1(context.Bvar0);
  Symbol members=and(set_in(e,ctx_lift(graph)),set_in(d,ctx_lift(graph)));
  return quant_all_implies(members,implies(eq_value(unary(key,e),unary(key,d)),
                                         eq_value(unary(value,e),unary(value,d))));
}
static Symbol component(Symbol s, Symbol op, bool right) {
  ThmBody h=*get_thm(theory_node(s).definition);
  theory_require(h.f==op,"function predicate shape");
  return right ? h.y : h.x;
}
static Symbol conjunct(Symbol s, bool right) { return component(s,boolean.And,right); }
static Symbol consequent(Symbol s) { return component(s,boolean.Impl,true); }

Symbol fun_domain(Symbol graph) { return set_image(graph,p0(context.Bvar0)); }
Symbol fun_image(Symbol graph) { return set_image(graph,p1(context.Bvar0)); }
Symbol fun_relation(Symbol graph) { return all_in(graph,shape(context.Bvar0)); }
Symbol fun_function(Symbol graph) { return and(fun_relation(graph),unique(graph,false)); }
Symbol fun_inverse(Symbol graph) { return set_image(graph,swap(context.Bvar0)); }
Symbol fun_injective(Symbol graph) { return and(fun_function(graph),fun_function(fun_inverse(graph))); }
Symbol fun_injective_conditions(Symbol graph) {
  return and(fun_relation(graph),and(unique(graph,false),unique(graph,true)));
}
Symbol fun_inverse_on(Symbol graph, Symbol domain) {
  Symbol selected=set_select(graph,set_in(p1(context.Bvar0),ctx_lift(domain)));
  return set_image(selected,swap(context.Bvar0));
}

static Theorem refl(Symbol guard, Symbol s) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,logic_from_truth(guard,proof_equation(eq_reflexive(s))));
}
static ConditionalEquation trans(ConditionalEquation ab, ConditionalEquation bc, Symbol a, Symbol b, Symbol c) {
  theory_require(ab.left==a && ab.right==b && bc.left==b && bc.right==c,"graph equality chain");
  return conditional_transitive(ab,bc);
}
static Theorem rewrite_member(Theorem member, ConditionalEquation equality, Symbol graph) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,conditional_truth(member,conditional_argument(sets.In,equality,graph,false)));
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

static Theorem swapped_member(Symbol graph, Symbol e, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Theorem law=set_image_membership(swap(e),graph,swap(context.Bvar0));
  Theorem parts=bool_implications_conjoin(member,refl(get_thm(member)->x,swap(e)));
  Theorem result=fol_exists_intro(get_thm(law)->f,e,parts);
  return theory_scratch_return(mark,logic_rewrite_reverse(result,law));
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
  ConditionalEquation shaped=trans(equality,coords,e,swap(w),pair(p0(e),p1(e)));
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
        ConditionalEquation same=trans(conditional_symmetry(ew1),conditional_equation(logic_extract(guard,key)),p1(w),p0(e),p0(d));
        same=trans(same,dz1,p1(w),p0(d),p1(z));
        result=apply_unique(logic_extract(guard,source),w,z,logic_and_left(first),logic_and_left(second),conditional_predicate(same));
        ConditionalEquation ew2=conditional_congruence(boolean.P1,ew,ew), dz2=conditional_congruence(boolean.P1,dz,dz);
        ConditionalEquation final=trans(ew2,conditional_equation(result),p1(e),p0(w),p0(z));
        final=trans(final,conditional_symmetry(dz2),p1(e),p0(z),p1(d));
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

/* e in inverse_on(g,a) gives an actual g-edge swap(e), its pair shape,
 * and p0(e) in a. Reconstruct the original edge explicitly. */
static Theorem inverse_edge_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol graph=v[0], a=v[1], e=v[2];
  Symbol guard=and(fun_relation(graph),set_in(e,fun_inverse_on(graph,a)));
  Theorem member=logic_extract(guard,set_in(e,fun_inverse_on(graph,a)));
  Symbol body=set_in(p1(context.Bvar0),ctx_lift(a)), selected=set_select(graph,body);
  Theorem exists=logic_rewrite(member,set_image_membership(e,selected,swap(context.Bvar0)));
  Symbol w=fol_witness(get_thm(exists)->y,true);
  Theorem pieces=fol_exists_eliminate(exists);
  ConditionalEquation equality=conditional_equation(logic_and_right(pieces));
  Theorem parts=logic_rewrite(logic_and_left(pieces),set_select_membership(w,graph,body));
  parts=logic_rewrite(parts,proof_congruence(boolean.And,proof_refl(set_in(w,graph)),fol_evaluate(w,body)));
  ConditionalEquation shaped=conditional_equation(logic_apply(fol_all_eliminate(logic_extract(guard,fun_relation(graph)),w),logic_and_left(parts)));
  ConditionalEquation first=conditional_congruence(boolean.P0,equality,equality);
  ConditionalEquation second=conditional_congruence(boolean.P1,equality,equality);
  ConditionalEquation swapped=conditional_congruence(boolean.Pair,second,first);
  ConditionalEquation original=trans(shaped,conditional_symmetry(swapped),w,pair(p0(w),p1(w)),swap(e));
  Theorem in_graph=rewrite_member(logic_and_left(parts),original,graph);
  Theorem in_a=rewrite_member(logic_and_right(parts),conditional_symmetry(first),a);
  ConditionalEquation coords=conditional_symmetry(conditional_congruence(boolean.Pair,first,second));
  shaped=trans(equality,coords,e,swap(w),pair(p0(e),p1(e)));
  return theory_scratch_return(mark,bool_implications_conjoin(conditional_predicate(shaped),bool_implications_conjoin(in_graph,in_a)));
}
PROFILE_PROOF(fun_inverse_edge, (Symbol graph, Symbol a, Symbol e), (graph,a,e)) {
  static const ProofRecipe recipe={.name="schema inverse edge",.arity=3,.derive_many=inverse_edge_derive};
  Symbol v[]={graph,a,e};
  return proof_recipe_apply_many(&recipe,v);
}
static Theorem inverse_edge(Symbol guard, Symbol graph, Symbol a, Symbol e, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Theorem relation=logic_and_left(logic_extract(guard,fun_injective_conditions(graph)));
  Theorem premises=bool_implications_conjoin(relation,member);
  return theory_scratch_return(mark,bool_implication_transitive(premises,fun_inverse_edge(graph,a,e)));
}
Theorem fun_inverse_member(Symbol graph, Symbol a, Symbol w, Theorem member, Theorem in_a) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=set_in(p1(context.Bvar0),ctx_lift(a)), selected=set_select(graph,body);
  Theorem parts=bool_implications_conjoin(member,logic_rewrite_reverse(in_a,fol_evaluate(w,body)));
  Theorem chosen=logic_rewrite_reverse(parts,set_select_membership(w,graph,body));
  Theorem law=set_image_membership(swap(w),selected,swap(context.Bvar0));
  parts=bool_implications_conjoin(chosen,refl(get_thm(member)->x,swap(w)));
  Theorem result=fol_exists_intro(get_thm(law)->f,w,parts);
  return theory_scratch_return(mark,logic_rewrite_reverse(result,law));
}

static Theorem fun_inverse_injection_derive(Symbol graph, Symbol a) {
  ScratchMark mark=theory_scratch_mark();
  Symbol b=fun_domain(graph), inv=fun_inverse_on(graph,a);
  Symbol hypothesis=and(fun_injective_conditions(graph),set_subset(a,fun_image(graph)));
  Symbol injection=cb_injection(a,b,inv), goal=conjunct(conjunct(injection,false),false);
  Symbol e=fol_witness(goal,false), guard=and(hypothesis,set_in(e,inv));
  Theorem parts=inverse_edge(guard,graph,a,e,logic_extract(guard,set_in(e,inv)));
  Theorem in_b=fun_projection_member(graph,swap(e),false,logic_and_left(logic_and_right(parts)));
  Theorem typed=bool_implications_conjoin(logic_and_right(logic_and_right(parts)),in_b);
  Theorem wellformed=fol_all_intro(goal,logic_curry(bool_implications_conjoin(logic_and_left(parts),typed)));

  goal=conjunct(conjunct(injection,false),true);
  Symbol x=fol_witness(goal,false), fiber=consequent(get_thm(fol_evaluate(x,fol_body(goal,false)))->f);
  guard=and(hypothesis,set_in(x,a));
  Theorem in_image=logic_apply(logic_weaken(guard,set_subset_eliminate(x,a,fun_image(graph))),logic_extract(guard,set_in(x,a)));
  Symbol w;
  parts=fun_projection_witness(graph,x,true,in_image,&w);
  ConditionalEquation equality=conditional_equation(logic_and_right(parts));
  Theorem member=logic_and_left(parts);
  Theorem in_a=rewrite_member(logic_extract(guard,set_in(x,a)),equality,a);
  Theorem reversed=fun_inverse_member(graph,a,w,member,in_a);
  ConditionalEquation coords=conditional_argument(boolean.Pair,conditional_symmetry(equality),p0(w),false);
  reversed=rewrite_member(reversed,coords,inv);
  in_b=fun_projection_member(graph,w,false,member);
  Theorem total=fol_all_intro(goal,logic_curry(fol_exists_intro(fiber,p0(w),bool_implications_conjoin(in_b,reversed))));

  /* Both uniqueness claims concern the same pair of inverse edges. Unpack
   * their witnesses once, then add each coordinate equality as a guard. */
  Symbol conditions=conjunct(injection,true);
  Symbol functional=conjunct(conditions,false), injective=conjunct(conditions,true);
  Theorem split=fol_all_conjunction(functional,injective);
  goal=get_thm(split)->out;
  Symbol zpair=fol_witness(goal,false), d=p1(zpair);
  e=p0(zpair);
  Symbol members=and(set_in(e,inv),set_in(d,inv));
  guard=and(hypothesis,members);
  Theorem ep=inverse_edge(guard,graph,a,e,logic_extract(guard,set_in(e,inv)));
  Theorem dp=inverse_edge(guard,graph,a,d,logic_extract(guard,set_in(d,inv)));
  Theorem first=logic_and_left(logic_and_right(ep)), second=logic_and_left(logic_and_right(dp));
  Symbol key1=eq_value(p0(e),p0(d)), key2=eq_value(p1(e),p1(d));
  Theorem source=logic_and_right(logic_extract(guard,fun_injective_conditions(graph)));
  source=fol_all_eliminate_both(source,pair(swap(e),swap(d)));
  source=logic_rewrite_reverse(source,bool_implies_distributive(
    and(set_in(swap(e),graph),set_in(swap(d),graph)),implies(key2,key1),implies(key1,key2)));
  source=logic_apply(source,bool_implications_conjoin(first,second));
  source=logic_rewrite(source,proof_equation(proof_instantiate(boolean.commutative,
    implies(key2,key1),implies(key1,key2))));
  Theorem both=logic_curry(source);
  both=logic_rewrite(both,bool_implies_distributive(members,implies(key1,key2),implies(key2,key1)));
  both=logic_rewrite(fol_all_intro(goal,both),split);
  Theorem result=bool_implications_conjoin(bool_implications_conjoin(wellformed,total),both);
  Theorem guard_eq=proof_congruence(boolean.And,proof_symm(fun_injective_criteria(graph)),
    proof_refl(set_subset(a,fun_image(graph))));
  result=logic_change_guard(result,guard_eq);
  return theory_scratch_return(mark,result);
}

/* A typed, total graph has exactly the declared domain. Onto gives the
 * corresponding image equality. Both inclusions use actual witnesses. */
static Theorem projection_equal(Symbol a, Symbol b, Symbol graph, bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol hypothesis=cb_bijection(a,b,graph), target=second ? b : a;
  Symbol projection=second ? fun_image(graph) : fun_domain(graph);
  Symbol x=set_subset_witness(projection,target), guard=and(hypothesis,set_in(x,projection)), w;
  Theorem parts=fun_projection_witness(graph,x,second,logic_extract(guard,set_in(x,projection)),&w);
  Theorem edge=logic_apply(logic_weaken(guard,cb_injection_edge(a,b,graph,w)),logic_and_left(parts));
  Theorem typed=logic_and_right(edge);
  typed=second ? logic_and_right(typed) : logic_and_left(typed);
  typed=rewrite_member(typed,conditional_symmetry(conditional_equation(logic_and_right(parts))),target);
  Theorem forward=set_subset_intro(projection,target,logic_curry(typed));

  x=set_subset_witness(target,projection); guard=and(hypothesis,set_in(x,target));
  Theorem all=logic_extract(guard,hypothesis);
  all=second ? logic_and_right(all) : logic_and_right(logic_and_left(logic_and_left(all)));
  Theorem exists=logic_apply(fol_all_eliminate(all,x),logic_extract(guard,set_in(x,target)));
  w=fol_witness(get_thm(exists)->y,true);
  parts=fol_exists_eliminate(exists);
  Symbol e=second ? pair(w,x) : pair(x,w);
  Theorem member=fun_projection_member(graph,e,second,logic_and_right(parts));
  Theorem backward=set_subset_intro(target,projection,logic_curry(member));
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(projection,target)));
}

PROFILE_PROOF(fun_bijection_properties, (Symbol a, Symbol b, Symbol graph), (a, b, graph)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol hypothesis=cb_bijection(a,b,graph), goal=fun_relation(graph);
  Symbol e=fol_witness(goal,false), guard=and(hypothesis,set_in(e,graph));
  Theorem edge=logic_apply(logic_weaken(guard,cb_injection_edge(a,b,graph,e)),logic_extract(guard,set_in(e,graph)));
  Theorem shapes=fol_all_intro(goal,logic_curry(logic_and_left(edge)));
  Theorem uniqueness=logic_and_right(logic_and_left(logic_assume(hypothesis)));
  Theorem injectable=bool_implications_conjoin(shapes,uniqueness);
  injectable=logic_rewrite_reverse(injectable,fun_injective_criteria(graph));
  Theorem domain=projection_equal(a,b,graph,false), image=projection_equal(a,b,graph,true);
  return theory_scratch_return(mark,bool_implications_conjoin(injectable,bool_implications_conjoin(domain,image)));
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

static Theorem fun_inverse_injection_recipe(const Symbol *v) {
  return fun_inverse_injection_derive(v[0],v[1]);
}
PROFILE_PROOF(fun_inverse_injection, (Symbol graph, Symbol a), (graph, a)) {
  static const ProofRecipe recipe={.name="schema fun_inverse_injection",.arity=2,
    .equation=false,.derive_many=fun_inverse_injection_recipe};
  Symbol arguments[]={graph, a};
  return proof_recipe_apply_many(&recipe,arguments);
}
