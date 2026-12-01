static Theorem subset_member(Symbol x,Symbol a,Symbol b,Theorem sub,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,sub));
  return apply(rule,member);
}

static Theorem orbit_retarget(DefinitionState *s,Symbol x,Theorem carrier,Theorem field){
  Symbol orbit=require_finite_orbit(s);
  Theorem data=logic_eq_congruence(boolean.Pair,carrier,field);
  return fol_object_congruence(data,term(orbit,context.Bvar0,ctx_lift(x)));
}

static Theorem fold_orbit(const Suppression *v,unsigned field,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,selector=v->cut[1].after.selector[field],darts=require_map_darts(v->s);
  Theorem shape=suppress_shape(v),d=exact(g,proof_diagonal_congruence(darts,shape));
  Theorem p=exact(g,proof_diagonal_congruence(selector,shape));
  return orbit_retarget(v->s,x,d,p);
}

static Theorem trimmed_face_orbit(const EdgeCut *cut,Symbol x,Theorem member){
  const MapView *m=&cut->before;
  DefinitionState *s=m->s;
  Symbol g=get_thm(member)->x,d=p0(m->map),f=p1(p1(p1(m->map)));
  Symbol z=cut->cut,drop=require_delete_dart_carrier(s);
  Theorem carrier=logic_weaken(g,cut->shape);
  Theorem skipGraph=select_field(logic_weaken(g,cut->fields),FACE);
  Theorem face=four_color_raw_map_field(s,m->selector[FACE],m->map,f,normal_identity(m,g));
  Theorem packs=fact(s,"map-permutations",m->map,Y,g);
  Theorem finite=logic_and_left(packs),perm=select_field(logic_and_right(packs),FACE);
  finite=rewrite(finite,fol_object_congruence(carrier,unary(require_finite(s),context.Bvar0)));
  Symbol permOp=require_permutation_on(s),b=context.Bvar0;
  Theorem pCarrier=fol_object_congruence(carrier,term(permOp,b,ctx_lift(m->graph[FACE])));
  Theorem pField=fol_object_congruence(face,term(permOp,ctx_lift(d),b));
  perm=rewrite(perm,chain(pCarrier,pField));
  Theorem cutCarrier=fol_object_congruence(carrier,term(drop,b,ctx_lift(z)));
  cutCarrier=chain(logic_weaken(g,cut->carrier),cutCarrier);
  Theorem kept=move_set(x,member,cutCarrier);
  Theorem typed=bool_implications_conjoin(perm,logic_weaken(g,cut->rawMember));
  Theorem need=bool_implications_conjoin(bool_implications_conjoin(finite,typed),kept);
  Theorem skip=apply(fact(s,"permutation-skip-orbit",pair(d,pair(f,z)),x,g),need);
  Theorem result=chain(orbit_retarget(s,x,cutCarrier,skipGraph),skip);
  Theorem old=logic_eq_symmetry(orbit_retarget(s,x,carrier,face));
  Theorem move=fol_object_congruence(old,term(drop,b,ctx_lift(z)));
  return chain(result,move);
}

static Theorem node_transport(const Suppression *v,Symbol x,Theorem survivor){
  const MapView *m=&v->cut[0].before,*h=&v->cut[1].after;
  DefinitionState *s=v->s;
  Symbol g=get_thm(survivor)->x,darts=require_map_darts(s),d=unary(darts,v->out);
  Theorem toRaw=exact(g,proof_diagonal_congruence(darts,suppress_shape(v)));
  Theorem named=move_set(x,survivor,logic_eq_symmetry(toRaw));
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->on),fol_align_conclusion(named,set_in(x,d)));
  Theorem value=apply(fact(s,"map-suppress-two-node",pair(m->map,v->x),x,g),input);
  Symbol node=require_map_node(s);
  Theorem stepShape=proof_congruence(m->at,proof_diagonal_congruence(node,suppress_shape(v)),proof_refl(x));
  Theorem begin=exact(g,proof_symm(stepShape));
  value=chain(begin,value);
  return fol_align_conclusion(value,eq_value(step(h,NODE,x),step(m,NODE,x)));
}

static Theorem closed_on_with_values(const Suppression *v,Symbol a,Theorem support,Theorem oldClosed,bool forward){
  const MapView *source=&v->cut[0].before,*after=&v->cut[1].after;
  const MapView *from=forward?source:after,*to=forward?after:source;
  Symbol op=require_closed_under(v->s),g=get_thm(support)->x;
  Theorem def=opened(op,a,to->graph[NODE]);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),h=both(g,set_in(x,a));
  Theorem member=logic_and_right(logic_assume(h));
  Theorem kept=subset_member(x,a,after->darts,support,member);
  Theorem current=open_fact(logic_weaken(h,oldClosed),opened(op,a,from->graph[NODE]));
  Theorem at=apply(fol_all_eliminate(current,x),member);
  Theorem equal=node_transport(v,x,kept);
  if(forward)equal=logic_eq_symmetry(equal);
  Theorem moved=move_point(a,at,equal);
  moved=fol_align_conclusion(moved,set_in(step(to,NODE,x),a));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(moved)),def);
}

static Theorem survivor_subset(const Suppression *v){
  Symbol a=v->cut[1].after.darts,d=v->cut[0].before.darts,x=set_subset_witness(a,d);
  Symbol h=both(v->g,set_in(x,a));
  Theorem first=logic_and_left(read_member(&v->cut[1],x,logic_and_right(logic_assume(h))));
  Theorem old=logic_and_left(read_member(&v->cut[0],x,first));
  return set_subset_intro(a,d,logic_curry(fol_align_conclusion(old,set_in(x,d))));
}

static Theorem closed_node_orbit(const MapView *m,Symbol root,Symbol g){
  return apply(fact(m->s,"orbit-closed",orbit_space(m,NODE),root,g),closed_carrier(m,g,NODE));
}

static Theorem suppress_node_orbit(const Suppression *v,Symbol x,Theorem survivor){
  const MapView *old=&v->cut[0].before,*next=&v->cut[1].after;
  DefinitionState *s=v->s;Symbol g=v->g,a=next->darts,d=old->darts,orb=require_finite_orbit(s);
  Symbol from=orbit_space(old,NODE),to=orbit_space(next,NODE);
  Symbol before=term(orb,from,x),after=term(orb,to,x);
  Theorem subset=survivor_subset(v);
  Theorem all=closed_on_with_values(v,a,truth(g,set_subset_reflexive(a)),closed_carrier(next,g,NODE),false);
  Theorem input=bool_implications_conjoin(subset,bool_implications_conjoin(survivor,all));
  Theorem support=apply(fact(s,"orbit-least",from,pair(x,a),g),input);

  Theorem oldHere=subset_member(x,a,d,subset,survivor);
  Theorem oldSelf=apply(fact(s,"orbit-self",from,x,g),oldHere);
  Theorem oldClosed=closed_on_with_values(v,before,support,closed_node_orbit(old,x,g),true);
  Theorem newBelow=apply(fact(s,"orbit-least",to,pair(x,before),g),
    bool_implications_conjoin(support,bool_implications_conjoin(oldSelf,oldClosed)));

  Theorem newSelf=apply(fact(s,"orbit-self",to,x,g),survivor);
  Theorem newSubset=fact(s,"orbit-subset",to,x,g);
  Theorem newClosed=closed_on_with_values(v,after,newSubset,closed_node_orbit(next,x,g),false);
  Theorem inside=apply(truth(g,set_subset_transitive(after,a,d)),bool_implications_conjoin(newSubset,subset));
  Theorem oldBelow=apply(fact(s,"orbit-least",from,pair(x,after),g),
    bool_implications_conjoin(inside,bool_implications_conjoin(newSelf,newClosed)));
  return fol_rewrite(bool_implications_conjoin(newBelow,oldBelow),set_extensionality(after,before));
}

static Theorem suppress_orbits(const Suppression *v,Symbol x,Theorem member){
  const EdgeCut *first=&v->cut[0],*second=&v->cut[1];
  Theorem live=raw_survivor(v,x,member);
  Theorem afterFirst=logic_and_left(read_member(second,x,live));
  Theorem one=trimmed_face_orbit(first,x,afterFirst),two=trimmed_face_orbit(second,x,live);
  Theorem move=fol_object_congruence(one,term(v->drop,context.Bvar0,ctx_lift(v->z)));
  Theorem face=chain(chain(fold_orbit(v,FACE,x,member),two),move);
  Theorem node=chain(fold_orbit(v,NODE,x,member),suppress_node_orbit(v,x,live));
  return bool_implications_conjoin(node,face);
}
