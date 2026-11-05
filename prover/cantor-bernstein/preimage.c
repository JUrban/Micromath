#include "prover/cantor-bernstein/preimage.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"

/* Let A=domain(f), B=domain(g), and write pre(r,S) for the original
 * r-edges whose second coordinate is in S, projected onto the first.
 * Obtain C = A \ pre(f, B \ pre(g,C)) by the bounded fixed-point proof.
 * The witness is f restricted outside C, union g reversed over C.
 * Its two branches have disjoint domains C / (A\C) and disjoint images
 * pre(g,C) / (B\pre(g,C)). Domain and image equalities are proved directly;
 * no intermediate inverse-injection or typed-bijection facts are needed. */

static Symbol and(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol not(Symbol a) { return unary(boolean.Not,a); }
static Symbol p0(Symbol a) { return unary(boolean.P0,a); }
static Symbol p1(Symbol a) { return unary(boolean.P1,a); }
static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair,a,b); }
static Symbol swap(Symbol e) { return pair(p1(e),p0(e)); }
static Symbol conjunct(Symbol s, bool right) {
  ThmBody h=*get_thm(theory_node(s).definition);
  theory_require(h.f==boolean.And,"preimage conjunction"); return right ? h.y : h.x;
}
static Symbol hypotheses(Symbol f, Symbol g) {
  return and(and(fun_injective_conditions(f),fun_injective_conditions(g)),
    and(set_subset(fun_domain(f),fun_image(g)),set_subset(fun_domain(g),fun_image(f))));
}
static Symbol fixed(Symbol f, Symbol g, Symbol c) {
  return and(hypotheses(f,g),eq_value(pre_transform(fun_domain(f),fun_domain(g),g,f,c),c));
}
static Symbol remaining_target(Symbol g, Symbol c) {
  return set_difference(fun_domain(g),pre_relation_image(g,c));
}
static Symbol forward_part(Symbol f, Symbol c) {
  return set_select(f,not(set_in(p0(context.Bvar0),ctx_lift(c))));
}
static Symbol graph(Symbol f, Symbol g, Symbol c) {
  return set_union2(forward_part(f,c),fun_inverse_on(g,c));
}
static Symbol branch(Symbol f, Symbol g, Symbol c, Symbol e, bool reverse) {
  return reverse ? and(set_in(swap(e),g),set_in(p0(e),c))
                 : and(set_in(e,f),not(set_in(p0(e),c)));
}
static Theorem refl(Symbol guard, Symbol value) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,logic_from_truth(guard,proof_equation(eq_reflexive(value))));
}
static Theorem rewrite_member(Theorem member, ConditionalEquation equality, Symbol set) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,conditional_truth(member,
    conditional_argument(sets.In,equality,set,false)));
}
static Theorem shape(Symbol guard, Symbol g, Symbol e, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Theorem relation=logic_and_left(logic_extract(guard,fun_injective_conditions(g)));
  return theory_scratch_return(mark,logic_apply(fol_all_eliminate(relation,e),member));
}
static Theorem both_unique_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0], e=v[1], d=v[2];
  Theorem both=logic_and_right(logic_assume(fun_injective_conditions(g)));
  both=fol_all_eliminate_both(both,pair(e,d));
  Symbol members=and(set_in(e,g),set_in(d,g)), k1=eq_value(p0(e),p0(d)), k2=eq_value(p1(e),p1(d));
  return theory_scratch_return(mark,logic_rewrite_reverse(both,bool_implies_distributive(members,
    term(boolean.Impl,k1,k2),term(boolean.Impl,k2,k1))));
}
static Theorem both_unique(Symbol guard, Symbol g, Symbol e, Symbol d, Theorem em, Theorem dm) {
  ScratchMark mark=theory_scratch_mark();
  static const ProofRecipe recipe={.name="schema direct graph uniqueness",.arity=3,.derive_many=both_unique_derive};
  Symbol v[]={g,e,d};
  Theorem law=logic_weaken(guard,proof_recipe_apply_many(&recipe,v));
  return theory_scratch_return(mark,logic_apply(law,bool_implications_conjoin(em,dm)));
}

/* Preimages are projections of original edges, never swapped graphs.
 * The witness result keeps selected-edge membership and coordinate equality;
 * pre_restriction separately unpacks that membership when it is needed. */
static Theorem pre_witness(Symbol g, Symbol s, Symbol x, Theorem member, Symbol *w) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=set_in(p1(context.Bvar0),ctx_lift(s)), selected=set_select(g,body);
  Theorem exists=logic_rewrite(member,set_image_membership(x,selected,p0(context.Bvar0)));
  *w=fol_witness(get_thm(exists)->y,true);
  return theory_scratch_return(mark,fol_exists_eliminate(exists));
}
/* Unpack only the selected-edge component; keep its coordinate equality
 * separate instead of conjoining it again and immediately projecting it. */
static Theorem pre_restriction(Symbol g, Symbol s, Symbol w, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=set_in(p1(context.Bvar0),ctx_lift(s));
  Theorem restriction=logic_rewrite(member,set_select_membership(w,g,body));
  return theory_scratch_return(mark,logic_rewrite(restriction,
    proof_congruence(boolean.And,proof_refl(set_in(w,g)),fol_evaluate(w,body))));
}
static Theorem pre_intro(Symbol g, Symbol s, Symbol e, Theorem member, Theorem index) {
  ScratchMark mark=theory_scratch_mark();
  Symbol guard=get_thm(member)->x, body=set_in(p1(context.Bvar0),ctx_lift(s)), selected=set_select(g,body);
  Theorem chosen=bool_implications_conjoin(member,logic_rewrite_reverse(index,fol_evaluate(e,body)));
  chosen=logic_rewrite_reverse(chosen,set_select_membership(e,g,body));
  Theorem law=set_image_membership(p0(e),selected,p0(context.Bvar0));
  Theorem result=fol_exists_intro(get_thm(law)->f,e,bool_implications_conjoin(chosen,refl(guard,p0(e))));
  return theory_scratch_return(mark,logic_rewrite_reverse(result,law));
}
static Theorem reflection_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol g=v[0], s=v[1], e=v[2], image=pre_relation_image(g,s), w;
  Symbol guard=and(fun_injective_conditions(g),and(set_in(e,g),set_in(p0(e),image)));
  Theorem parts=pre_witness(g,s,p0(e),logic_extract(guard,set_in(p0(e),image)),&w);
  Theorem selected=pre_restriction(g,s,w,logic_and_left(parts));
  Theorem both=both_unique(guard,g,e,w,logic_extract(guard,set_in(e,g)),logic_and_left(selected));
  ConditionalEquation equality=conditional_equation(logic_apply(logic_and_left(both),logic_and_right(parts)));
  return theory_scratch_return(mark,rewrite_member(logic_and_right(selected),conditional_symmetry(equality),s));
}
static Theorem reflection(Symbol guard, Symbol g, Symbol s, Symbol e, Theorem member, Theorem image) {
  ScratchMark mark=theory_scratch_mark();
  static const ProofRecipe recipe={.name="schema preimage reflection",.arity=3,.derive_many=reflection_derive};
  Symbol v[]={g,s,e};
  Theorem premises=bool_implications_conjoin(logic_extract(guard,fun_injective_conditions(g)),
    bool_implications_conjoin(member,image));
  return theory_scratch_return(mark,bool_implication_transitive(premises,proof_recipe_apply_many(&recipe,v)));
}
static ConditionalEquation cut_at(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol x) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=fun_domain(f), b=fun_domain(g), tc=pre_transform(a,b,g,f,c), image=pre_relation_image(f,remaining_target(g,c));
  ConditionalEquation equality=conditional_symmetry(conditional_equation(logic_extract(guard,eq_value(tc,c))));
  equality=conditional_argument(sets.In,equality,x,true);
  ConditionalEquation result=conditional_endpoints(equality,proof_refl(set_in(x,c)),set_difference_membership(x,a,image));
  return conditional_return(mark,result);
}
static Theorem outside_pre(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol x, Theorem in_a, Theorem outside) {
  ScratchMark mark=theory_scratch_mark();
  ConditionalEquation equation=cut_at(guard,f,g,c,x);
  ConditionalEquation changed=conditional_congruence(boolean.Not,equation,equation);
  Theorem neg=conditional_truth(outside,changed);
  Symbol a=set_in(x,fun_domain(f)), b=set_in(x,pre_relation_image(f,remaining_target(g,c)));
  neg=logic_rewrite_reverse(neg,bool_implies_not_and(a,b));
  return theory_scratch_return(mark,logic_apply(neg,in_a));
}
static Theorem pre_outside(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol x, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=set_in(x,fun_domain(f)), b=set_in(x,pre_relation_image(f,remaining_target(g,c)));
  Theorem negative=bool_implication_transitive(member,bool_or_intro(not(a),b,true));
  negative=logic_rewrite_reverse(negative,proof_expand(boolean.Impl,a,b));
  negative=logic_rewrite(negative,bool_implies_not_and(a,b));
  ConditionalEquation eq=cut_at(guard,f,g,c,x);
  eq=conditional_congruence(boolean.Not,eq,eq);
  return theory_scratch_return(mark,conditional_truth(negative,conditional_symmetry(eq)));
}
static Theorem forward_bound_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol f=v[0], g=v[1], c=v[2], e=v[3];
  Symbol guard=and(fixed(f,g,c),branch(f,g,c,e,false));
  Theorem member=logic_extract(guard,set_in(e,f));
  Theorem in_a=fun_projection_member(f,e,false,member);
  Theorem image=outside_pre(guard,f,g,c,p0(e),in_a,logic_extract(guard,not(set_in(p0(e),c))));
  return theory_scratch_return(mark,reflection(guard,f,remaining_target(g,c),e,member,image));
}
static Theorem forward_bound(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol e, Theorem selected) {
  ScratchMark mark=theory_scratch_mark();
  static const ProofRecipe recipe={.name="schema direct forward bound",.arity=4,.derive_many=forward_bound_derive};
  Symbol v[]={f,g,c,e};
  return theory_scratch_return(mark,bool_implication_transitive(
    bool_implications_conjoin(logic_extract(guard,fixed(f,g,c)),selected),proof_recipe_apply_many(&recipe,v)));
}

static Theorem forward_member(Symbol f, Symbol g, Symbol c, Symbol e, Theorem member, Theorem outside) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=not(set_in(p0(context.Bvar0),ctx_lift(c)));
  Theorem parts=bool_implications_conjoin(member,logic_rewrite_reverse(outside,fol_evaluate(e,body)));
  parts=logic_rewrite_reverse(parts,set_select_membership(e,f,body));
  parts=logic_or_intro(parts,set_in(e,fun_inverse_on(g,c)),false);
  return theory_scratch_return(mark,logic_rewrite_reverse(parts,set_union2_membership(e,forward_part(f,c),fun_inverse_on(g,c))));
}
static Theorem reverse_member(Symbol f, Symbol g, Symbol c, Symbol e, Theorem member, Theorem inside) {
  ScratchMark mark=theory_scratch_mark();
  Theorem result=fun_inverse_member(g,c,e,member,inside);
  result=logic_or_intro(result,set_in(swap(e),forward_part(f,c)),true);
  return theory_scratch_return(mark,logic_rewrite_reverse(result,set_union2_membership(swap(e),forward_part(f,c),fun_inverse_on(g,c))));
}
static Theorem edge_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol f=v[0], g=v[1], c=v[2], e=v[3], h=graph(f,g,c);
  Symbol premises=and(fun_injective_conditions(f),fun_injective_conditions(g)), guard=and(premises,set_in(e,h));
  Theorem either=logic_rewrite(logic_extract(guard,set_in(e,h)),set_union2_membership(e,forward_part(f,c),fun_inverse_on(g,c)));
  Theorem cases[2];
  for (unsigned i=0;i<2;++i) {
    Symbol part=i ? fun_inverse_on(g,c) : forward_part(f,c), local=and(guard,set_in(e,part));
    Theorem member=logic_extract(local,set_in(e,part)), shaped, selected;
    if (i) {
      Theorem relation=logic_and_left(logic_extract(local,fun_injective_conditions(g)));
      Theorem parts=bool_implication_transitive(bool_implications_conjoin(relation,member),fun_inverse_edge(g,c,e));
      shaped=logic_and_left(parts); selected=logic_and_right(parts);
    } else {
      Symbol body=not(set_in(p0(context.Bvar0),ctx_lift(c)));
      selected=logic_rewrite(member,set_select_membership(e,f,body));
      selected=logic_rewrite(selected,proof_congruence(boolean.And,proof_refl(set_in(e,f)),fol_evaluate(e,body)));
      shaped=shape(local,f,e,logic_and_left(selected));
    }
    selected=logic_or_intro(selected,branch(f,g,c,e,!i),i!=0);
    cases[i]=bool_implications_conjoin(shaped,selected);
  }
  return theory_scratch_return(mark,logic_curry(logic_or_cases(either,cases[0],cases[1])));
}
static Theorem edge(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol e, Theorem member) {
  ScratchMark mark=theory_scratch_mark();
  static const ProofRecipe recipe={.name="schema direct glued edge",.arity=4,.derive_many=edge_derive};
  Symbol v[]={f,g,c,e};
  return theory_scratch_return(mark,logic_apply(logic_weaken(guard,proof_recipe_apply_many(&recipe,v)),member));
}

PROFILE_STATIC_PROOF(direct_relation, (Symbol f, Symbol g, Symbol c), (f,g,c)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol h=graph(f,g,c), goal=fun_relation(h), e=fol_witness(goal,false);
  Symbol guard=and(fixed(f,g,c),set_in(e,h));
  Theorem shaped=logic_and_left(edge(guard,f,g,c,e,logic_extract(guard,set_in(e,h))));
  return theory_scratch_return(mark,fol_all_intro(goal,logic_curry(shaped)));
}
static Theorem mixed_collision_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol f=v[0], g=v[1], c=v[2], e=v[3], d=v[4];
  Symbol guard=and(fixed(f,g,c),and(branch(f,g,c,e,false),and(branch(f,g,c,d,true),eq_value(p1(e),p1(d)))));
  Theorem first=logic_extract(guard,branch(f,g,c,e,false)), second=logic_extract(guard,branch(f,g,c,d,true));
  Theorem bound=forward_bound(guard,f,g,c,e,first);
  bound=logic_rewrite(bound,set_difference_membership(p1(e),fun_domain(g),pre_relation_image(g,c)));
  Theorem positive=pre_intro(g,c,swap(d),logic_and_left(second),logic_and_right(second));
  positive=rewrite_member(positive,conditional_symmetry(conditional_equation(logic_extract(guard,eq_value(p1(e),p1(d))))),pre_relation_image(g,c));
  return theory_scratch_return(mark,logic_contradiction(positive,logic_and_right(bound),boolean.False));
}
static Theorem mixed_collision(Symbol f, Symbol g, Symbol c, Symbol e, Symbol d) {
  static const ProofRecipe recipe={.name="schema direct mixed collision",.arity=5,.derive_many=mixed_collision_derive};
  Symbol v[]={f,g,c,e,d}; return proof_recipe_apply_many(&recipe,v);
}
PROFILE_STATIC_PROOF(mixed_collision_selected,
    (Symbol guard, Symbol f, Symbol g, Symbol c, Symbol e, Symbol d, ConditionalEquation key),
    (guard,f,g,c,e,d,key)) {
  ScratchMark mark=theory_scratch_mark();
  theory_require(key.condition==guard && key.left==p1(e) && key.right==p1(d),"collision selection endpoints");
  Theorem first=logic_extract(guard,branch(f,g,c,e,false)), second=logic_extract(guard,branch(f,g,c,d,true));
  Theorem bound=forward_bound(guard,f,g,c,e,first);
  bound=logic_rewrite(bound,set_difference_membership(p1(e),fun_domain(g),pre_relation_image(g,c)));
  Theorem positive=pre_intro(g,c,swap(d),logic_and_left(second),logic_and_right(second));
  positive=rewrite_member(positive,conditional_symmetry(key),pre_relation_image(g,c));
  return theory_scratch_return(mark,logic_contradiction(positive,logic_and_right(bound),boolean.False));
}
PROFILE_STATIC_PROOF(direct_unique, (Symbol f, Symbol g, Symbol c), (f,g,c)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol h=graph(f,g,c), conditions=conjunct(fun_injective_conditions(h),true);
  Theorem split=fol_all_conjunction(conjunct(conditions,false),conjunct(conditions,true));
  Symbol goal=get_thm(split)->out, z=fol_witness(goal,false), e=p0(z), d=p1(z);
  Symbol members=and(set_in(e,h),set_in(d,h)), guard=and(fixed(f,g,c),members);
  Symbol k1=eq_value(p0(e),p0(d)), k2=eq_value(p1(e),p1(d));
  Theorem first=logic_and_right(edge(guard,f,g,c,e,logic_extract(guard,set_in(e,h))));
  Theorem second=logic_and_right(edge(guard,f,g,c,d,logic_extract(guard,set_in(d,h))));
  Theorem cases[2];
  for (unsigned i=0;i<2;++i) {
    Symbol local=and(guard,branch(f,g,c,e,i!=0));
    Theorem inner[2];
    for (unsigned j=0;j<2;++j) {
      Symbol both=and(local,branch(f,g,c,d,j!=0));
      Theorem ep=logic_extract(both,branch(f,g,c,e,i!=0)), dp=logic_extract(both,branch(f,g,c,d,j!=0));
      if (i==j) {
        Theorem result=both_unique(both,i ? g : f,i ? swap(e) : e,i ? swap(d) : d,logic_and_left(ep),logic_and_left(dp));
        if (i) result=logic_rewrite(result,proof_equation(proof_instantiate(boolean.commutative,
          term(boolean.Impl,k2,k1),term(boolean.Impl,k1,k2))));
        inner[j]=result;
      } else {
        Symbol u=i ? d : e, v=i ? e : d;
        Symbol fg=and(both,k1), ig=and(both,k2);
        ConditionalEquation key=conditional_equation(logic_extract(fg,k1)); if (i) key=conditional_symmetry(key);
        /* u is outside C, v inside C. */
        Theorem in_v=logic_extract(fg,set_in(p0(v),c));
        Theorem in_u=rewrite_member(in_v,conditional_symmetry(key),c);
        Theorem fun=logic_contradiction(in_u,logic_extract(fg,not(set_in(p0(u),c))),k2);
        key=conditional_equation(logic_extract(ig,k2)); if (i) key=conditional_symmetry(key);
        Theorem impossible;
        if (conditional_equations_are_ite()) {
          impossible=mixed_collision_selected(ig,f,g,c,u,v,key);
        } else {
          Theorem premises=bool_implications_conjoin(logic_extract(ig,fixed(f,g,c)),
            bool_implications_conjoin(logic_extract(ig,branch(f,g,c,u,false)),
              bool_implications_conjoin(logic_extract(ig,branch(f,g,c,v,true)),conditional_predicate(key))));
          impossible=bool_implication_transitive(premises,mixed_collision(f,g,c,u,v));
        }
        Theorem inj=logic_contradiction(impossible,logic_from_truth(ig,proof_refl(boolean.True)),k1);
        inner[j]=bool_implications_conjoin(logic_curry(fun),logic_curry(inj));
      }
    }
    cases[i]=logic_or_cases(logic_weaken(local,second),inner[0],inner[1]);
  }
  Theorem result=logic_curry(logic_or_cases(first,cases[0],cases[1]));
  result=logic_rewrite(result,bool_implies_distributive(members,term(boolean.Impl,k1,k2),term(boolean.Impl,k2,k1)));
  return theory_scratch_return(mark,logic_rewrite(fol_all_intro(goal,result),split));
}

/* Prove the final domain and image directly, avoiding typed-total-graph
 * predicates and their subsequent conversion back to projection images. */
static Theorem upper_case(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol e, bool second, bool reverse) {
  ScratchMark mark=theory_scratch_mark();
  Theorem selected=logic_extract(guard,branch(f,g,c,e,reverse));
  Theorem result;
  if (reverse) {
    if (second) result=fun_projection_member(g,swap(e),false,logic_and_left(selected));
    else result=logic_and_left(conditional_truth(logic_and_right(selected),cut_at(guard,f,g,c,p0(e))));
  } else {
    if (!second) result=fun_projection_member(f,e,false,logic_and_left(selected));
    else result=logic_and_left(logic_rewrite(forward_bound(guard,f,g,c,e,selected),
      set_difference_membership(p1(e),fun_domain(g),pre_relation_image(g,c))));
  }
  return theory_scratch_return(mark,result);
}
static Theorem lower_case(Symbol guard, Symbol f, Symbol g, Symbol c, Symbol x, bool second, bool yes) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=fun_domain(f), b=fun_domain(g), h=graph(f,g,c), d=remaining_target(g,c), w;
  Theorem parts, member, equality, chosen;
  if (!second && yes) {
    Theorem in_image=logic_apply(logic_weaken(guard,set_subset_eliminate(x,a,fun_image(g))),logic_extract(guard,set_in(x,a)));
    parts=fun_projection_witness(g,x,true,in_image,&w);
    member=logic_and_left(parts); equality=logic_and_right(parts);
    Theorem inside=rewrite_member(logic_extract(guard,set_in(x,c)),conditional_equation(equality),c);
    chosen=reverse_member(f,g,c,w,member,inside);
    chosen=fun_projection_intro(h,x,swap(w),false,chosen,equality);
  } else if (!second) {
    /* x is already in domain(f); its ordinary f-edge suffices. There is
     * no need to derive membership in the smaller preimage of d. */
    parts=fun_projection_witness(f,x,false,logic_extract(guard,set_in(x,a)),&w);
    member=logic_and_left(parts); equality=logic_and_right(parts);
    ConditionalEquation eq=conditional_argument(sets.In,conditional_equation(equality),c,false);
    eq=conditional_congruence(boolean.Not,eq,eq);
    Theorem outside=conditional_truth(logic_extract(guard,not(set_in(x,c))),eq);
    chosen=forward_member(f,g,c,w,member,outside);
    chosen=fun_projection_intro(h,x,w,false,chosen,equality);
  } else if (yes) {
    parts=pre_witness(g,c,x,logic_extract(guard,set_in(x,pre_relation_image(g,c))),&w);
    Theorem selected=pre_restriction(g,c,w,logic_and_left(parts));
    member=logic_and_left(selected); equality=logic_and_right(parts);
    chosen=reverse_member(f,g,c,w,member,logic_and_right(selected));
    chosen=fun_projection_intro(h,x,swap(w),true,chosen,equality);
  } else {
    Theorem in_image=logic_apply(logic_weaken(guard,set_subset_eliminate(x,b,fun_image(f))),logic_extract(guard,set_in(x,b)));
    parts=fun_projection_witness(f,x,true,in_image,&w);
    member=logic_and_left(parts); equality=logic_and_right(parts);
    Theorem index=logic_rewrite_reverse(bool_implications_conjoin(logic_extract(guard,set_in(x,b)),
      logic_extract(guard,not(set_in(x,pre_relation_image(g,c))))),set_difference_membership(x,b,pre_relation_image(g,c)));
    index=rewrite_member(index,conditional_equation(equality),d);
    Theorem image=pre_intro(f,d,w,member,index);
    chosen=forward_member(f,g,c,w,member,pre_outside(guard,f,g,c,p0(w),image));
    chosen=fun_projection_intro(h,x,w,true,chosen,equality);
  }
  return theory_scratch_return(mark,chosen);
}
PROFILE_STATIC_PROOF(direct_projection, (Symbol f, Symbol g, Symbol c, bool second), (f,g,c,second)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol h=graph(f,g,c), projection=second ? fun_image(h) : fun_domain(h), target=second ? fun_domain(g) : fun_domain(f);
  Symbol x=set_subset_witness(projection,target), guard=and(fixed(f,g,c),set_in(x,projection)), e;
  Theorem parts=fun_projection_witness(h,x,second,logic_extract(guard,set_in(x,projection)),&e);
  Theorem alternatives=logic_and_right(edge(guard,f,g,c,e,logic_and_left(parts)));
  Theorem cases[2];
  for (unsigned i=0;i<2;++i) cases[i]=upper_case(and(guard,branch(f,g,c,e,i!=0)),f,g,c,e,second,i!=0);
  Theorem upper=logic_or_cases(alternatives,cases[0],cases[1]);
  upper=rewrite_member(upper,conditional_symmetry(conditional_equation(logic_and_right(parts))),target);
  upper=set_subset_intro(projection,target,logic_curry(upper));
  x=set_subset_witness(target,projection); guard=and(fixed(f,g,c),set_in(x,target));
  Symbol condition=second ? set_in(x,pre_relation_image(g,c)) : set_in(x,c);
  Theorem choices=logic_from_truth(guard,proof_symm(bool_or_complement(condition)));
  Theorem yes=lower_case(and(guard,condition),f,g,c,x,second,true);
  Theorem no=lower_case(and(guard,not(condition)),f,g,c,x,second,false);
  Theorem lower=set_subset_intro(target,projection,logic_curry(logic_or_cases(choices,yes,no)));
  return theory_scratch_return(mark,logic_rewrite(bool_implications_conjoin(upper,lower),set_extensionality(projection,target)));
}
PROFILE_PROOF(cb_function_preimage, (Symbol f, Symbol g), (f,g)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=fun_domain(f), b=fun_domain(g), c=pre_cut(a,b,g,f), h=graph(f,g,c);
  Symbol internal=hypotheses(f,g);
  Theorem equation=logic_from_truth(internal,pre_fixed_point(a,b,g,f));
  Theorem premises=bool_implications_conjoin(logic_assume(internal),equation);
  Theorem injective=bool_implications_conjoin(direct_relation(f,g,c),direct_unique(f,g,c));
  injective=logic_rewrite_reverse(injective,fun_injective_criteria(h));
  Theorem properties=bool_implications_conjoin(injective,
    bool_implications_conjoin(direct_projection(f,g,c,false),direct_projection(f,g,c,true)));
  properties=bool_implication_transitive(premises,properties);
  Symbol statement=cb_function_statement(f,g);
  ThmBody goal=*get_thm(theory_node(statement).definition);
  Theorem guard_eq=proof_congruence(boolean.And,
    proof_congruence(boolean.And,proof_symm(fun_injective_criteria(f)),proof_symm(fun_injective_criteria(g))),
    proof_refl(and(set_subset(a,fun_image(g)),set_subset(b,fun_image(f)))));
  properties=logic_change_guard(properties,guard_eq);
  Symbol evaluated=get_thm(fol_evaluate(h,fol_body(goal.y,true)))->f;
  properties=logic_rewrite(properties,fol_equal(get_thm(properties)->y,evaluated));
  return theory_scratch_return(mark,proof_equation(fol_exists_intro(goal.y,h,properties)));
}
