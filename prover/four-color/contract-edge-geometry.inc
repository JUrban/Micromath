static Theorem geometry_old_member(const ContractEdge *v,Symbol u,Theorem live) {
  Theorem second=contract_member(v,u,live);
  Theorem first=logic_and_left(cut_member(&v->second,u,second));
  return logic_and_left(cut_member(&v->first,u,first));
}

static Theorem inherit_at(const ContractEdge *v,Symbol u,Theorem live) {
  Symbol g=get_thm(live)->x,cut=pair(v->first.before.map,v->x);
  Theorem base=logic_weaken(g,v->input);
  return apply(fact(v->s,"map-contract-edge-inherited",cut,u,g),bool_implications_conjoin(base,live));
}

static Theorem contract_edge_plain(const ContractEdge *v) {
  DefinitionState *s=v->s;
  Symbol m=v->first.before.map,h=term(v->contract,m,v->x),at=v->first.before.at;
  Symbol darts=unary(require_map_darts(s),h),field=require_map_edge(s),edge=unary(field,h),oldEdge=v->first.before.graph[EDGE];
  Theorem def=opened(v->plain,h,h);
  Symbol all=get_thm(def)->f,u=fol_witness(all,false),g=both(v->guard,set_in(u,darts)),b=context.Bvar0;
  Symbol e=term(at,edge,u),old=term(at,oldEdge,u);
  Theorem live=logic_and_right(logic_assume(g));
  Theorem source=geometry_old_member(v,u,live);
  Theorem plain=member_rows(v->plainRows,u,source);
  Theorem close=fact(s,"map-closed-carrier",h,Y,g);
  close=logic_and_left(fol_rewrite(close,opened(require_map_closed(s),h,darts)));
  Theorem rows=fol_rewrite(close,opened(require_closed_under(s),darts,edge));
  Theorem mate=member_rows(rows,u,live);
  Theorem one=inherit_at(v,u,live),two=inherit_at(v,e,mate);
  Theorem reply=fol_object_congruence(one,term(at,ctx_lift(oldEdge),b));
  Theorem involution=chain(chain(two,reply),logic_and_left(plain));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(one),neg(eq_value(b,ctx_lift(u))));
  Theorem distinct=rewrite(fol_align_conclusion(logic_and_right(plain),neg(eq_value(old,u))),changed);
  Theorem result=fol_all_intro(all,logic_curry(bool_implications_conjoin(involution,distinct)));
  return fol_rewrite_reverse(result,def);
}

static Theorem contract_orbit_subset(const ContractEdge *v,Symbol old,Symbol newer,Theorem exactOrbit) {
  DefinitionState *s=v->s;
  Symbol g=get_thm(exactOrbit)->x;
  Symbol x=set_subset_witness(newer,old),clip=term(v->drop,old,v->x);
  Symbol h=both(g,set_in(x,newer));
  Theorem input=logic_and_right(logic_assume(h));
  Theorem clipped=move_set(x,input,logic_weaken(h,exactOrbit));
  Theorem once=logic_and_left(rewrite(clipped,delete_member(s,clip,v->mate,x,h)));
  Theorem origin=logic_and_left(rewrite(once,delete_member(s,old,v->x,x,h)));
  Symbol expected=set_in(x,old);
  return set_subset_intro(newer,old,logic_curry(fol_align_conclusion(origin,expected)));
}

static Theorem geometry_nat_ordinal(DefinitionState *s,Symbol n,Theorem natural) {
  return logic_and_left(fol_rewrite(natural,opened(require_natural(s),n,n)));
}

static Theorem contract_edge_precubic(const ContractEdge *v) {
  DefinitionState *s=v->s;
  Symbol m=v->first.before.map,h=term(v->contract,m,v->x),precubic=require_map_precubic(s),card=require_nat_cardinality(s);
  Symbol d=unary(require_map_darts(s),h),node=require_map_node(s),orbit=require_finite_orbit(s),b=context.Bvar0;
  Symbol initial=both(v->guard,unary(precubic,m));
  Theorem def=opened(precubic,h,h);
  Symbol all=get_thm(def)->f,u=fol_witness(all,false),g=both(initial,set_in(u,d));
  Theorem live=logic_and_right(logic_assume(g)),source=geometry_old_member(v,u,live);
  Theorem before=logic_extract(g,unary(precubic,m));
  before=fol_rewrite(before,opened(precubic,m,m));
  Theorem bound=member_rows(before,u,source);
  const ContractMap *old=&v->first.before;
  Symbol sourceSpace=pair(old->darts,old->graph[NODE]),a=term(orbit,sourceSpace,u);
  Symbol newer=term(orbit,pair(d,unary(node,h)),u);
  Theorem orbits=apply(fact(s,"map-contract-edge-orbits",pair(m,v->x),u,g),
    bool_implications_conjoin(logic_weaken(g,v->input),live));
  Theorem subset=contract_orbit_subset(v,a,newer,logic_and_right(orbits));
  Theorem finiteD=logic_and_left(fact(s,"map-permutations",m,Y,g));
  Theorem finite=apply(fact(s,"orbit-finite",sourceSpace,u,g),finiteD);
  Theorem data=bool_implications_conjoin(finite,subset);
  Theorem finiteNew=apply(truth(g,cardinal_truth(s,"finite-subset",newer,a)),data);
  Theorem cardinal=apply(truth(g,cardinal_truth(s,"finite-subset-cardinality",newer,a)),data);
  Theorem oldCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",a,Y)),finite);
  Theorem newCard=apply(truth(g,cardinal_truth(s,"finite-cardinality",newer,Y)),finiteNew);
  Symbol natOld=unary(card,a),natNew=unary(card,newer),four=require_four_colors(s);
  Theorem x=fol_object_congruence(logic_eq_symmetry(newCard),set_subset(b,ctx_lift(unary(require_cardinality(s),a))));
  Theorem y=fol_object_congruence(logic_eq_symmetry(oldCard),set_subset(ctx_lift(natNew),b));
  Theorem smaller=rewrite(rewrite(cardinal,x),y);
  Theorem newNat=truth(g,cardinal_truth(s,"nat-cardinality-natural",newer,Y));
  Theorem oldNat=truth(g,cardinal_truth(s,"nat-cardinality-natural",a,Y));
  Theorem ordinals=bool_implications_conjoin(geometry_nat_ordinal(s,natNew,newNat),geometry_nat_ordinal(s,natOld,oldNat));
  const SetTheoryChallenge *order=set_theory_challenge("ordinal-subset-order");
  Theorem owned=proof_equation(require_set_theory_theorem(s,order));
  Theorem open=opened(require_set_theory_challenge(s,order),X,Y);
  Theorem law=proof_template_instantiate(proof_trans(owned,open),natNew,natOld);
  Theorem cases=rewrite(smaller,apply(truth(g,law),ordinals));
  Symbol strict=set_in(natNew,natOld),same=eq_value(natNew,natOld);
  Symbol yes=both(g,strict),equal=both(g,same);
  Theorem fourNat=truth(yes,four_color_ordinal_literal_natural(s,4));
  fourNat=fol_align_conclusion(fourNat,unary(require_natural(s),four));
  Theorem ordinal=geometry_nat_ordinal(s,four,fourNat);
  Theorem properties=fol_rewrite(ordinal,opened(require_ordinal(s),four,four));
  Theorem trans=fol_rewrite(logic_and_left(properties),set_theory_definition(sets.IsTransitiveSet,four,four));
  Theorem less=set_theory_transitive_member(four,natOld,natNew,trans,
    fol_align_conclusion(logic_weaken(yes,bound),set_in(natOld,four)),logic_and_right(logic_assume(yes)));
  Theorem equality=logic_eq_symmetry(logic_and_right(logic_assume(equal)));
  Theorem value=fol_object_congruence(equality,set_in(b,ctx_lift(four)));
  Theorem equalBound=rewrite(logic_weaken(equal,bound),value);
  Theorem result=logic_or_cases(cases,less,equalBound);
  Theorem conclude=fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
  return fol_align_conclusion(conclude,unary(precubic,h));
}
