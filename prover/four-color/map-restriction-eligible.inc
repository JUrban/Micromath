static Theorem restriction_point_facts(const Restriction *r,const char *law,Symbol x,Theorem member){
  const MapFields *m=&r->source;
  Symbol g=get_thm(member)->x;
  return apply(fact(m->s,law,pair(m->map,r->subset),x,g),
    bool_implications_conjoin(logic_weaken(g,r->on),member));
}

static Theorem restricted_plain_row(const Restriction *r,Symbol x,Theorem member,Theorem old){
  const MapFields *m=&r->source;
  Symbol edge=unary(m->selector[EDGE],r->map),ex=at(m,m->graph[EDGE],x);
  Theorem values=restriction_point_facts(r,"map-restriction-values",x,member);
  Theorem first=logic_and_left(values);
  Theorem twice=fol_object_congruence(first,at(m,ctx_lift(edge),context.Bvar0));
  Theorem in=old_value_in(r,EDGE,x,member);
  Theorem more=restriction_point_facts(r,"map-restriction-values",ex,in);
  Theorem law=chain(chain(twice,logic_and_left(more)),logic_and_left(old));
  Theorem same=fol_object_congruence(first,neg(eq_value(context.Bvar0,ctx_lift(x))));
  Theorem distinct=rewrite(logic_and_right(old),logic_eq_symmetry(same));
  return bool_implications_conjoin(law,distinct);
}

static Theorem restricted_orbit_row(const Restriction *r,Symbol x,Theorem member,Theorem old,bool bridge){
  const MapFields *m=&r->source;
  Theorem orbits[3];split_three(restriction_point_facts(r,"map-restriction-orbits",x,member),orbits);
  Theorem change;
  if(bridge){
    Theorem values=restriction_point_facts(r,"map-restriction-values",x,member);
    Theorem in=logic_eq_congruence(sets.In,logic_and_left(values),orbits[FACE]);
    change=fol_object_congruence(in,neg(context.Bvar0));
  }else{
    Symbol card=require_nat_cardinality(m->s),four=require_four_colors(m->s);
    change=fol_object_congruence(orbits[NODE],set_in(unary(card,context.Bvar0),ctx_lift(four)));
  }
  return rewrite(old,logic_eq_symmetry(change));
}

static Theorem restricted_property(const Restriction *r,Symbol op,Theorem source,Theorem carrier){
  const MapFields *m=&r->source;
  Symbol g=m->guard,a=r->subset,d=unary(require_map_darts(m->s),r->map);
  Theorem def=opened(op,r->map,r->map),previous=opened(op,m->map,m->map);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),local=both(g,set_in(x,d));
  Theorem in=member_set(x,logic_and_right(logic_assume(local)),logic_weaken(local,carrier));
  Theorem ambient=member_of_subset(x,a,m->darts,r->inside,in);
  Theorem before=open_fact(logic_weaken(local,source),previous);
  Theorem atOld=apply(fol_all_eliminate(before,x),ambient),row;
  if(op==require_map_plain(m->s))row=restricted_plain_row(r,x,in,atOld);
  else row=restricted_orbit_row(r,x,in,atOld,op==require_map_bridgeless(m->s));
  ThmBody goal=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(row,goal.y))),def);
}

static Theorem restriction_eligible(const Restriction *r,Theorem eligible){
  const MapFields *m=&r->source;
  DefinitionState *s=m->s;Symbol g=m->guard,op=require_map_eligible(s);
  Theorem original=open_fact(eligible,opened(op,m->map,m->map));
  Theorem rValid=apply(fact(s,"map-restriction-valid",m->map,r->subset,g),r->on);
  Theorem carrier=logic_and_left(logic_and_right(rValid)),props[3];
  split_three(logic_and_right(original),props);
  Symbol predicates[]={require_map_bridgeless(s),require_map_plain(s),require_map_precubic(s)};
  for(unsigned i=0;i<3;++i)props[i]=restricted_property(r,predicates[i],props[i],carrier);
  Theorem planar=apply(fact(s,"map-restriction-planar",m->map,r->subset,g),
    bool_implications_conjoin(r->on,logic_and_left(original)));
  Theorem all=bool_implications_conjoin(planar,join_three(props));
  return fol_rewrite_reverse(all,opened(op,r->map,r->map));
}

static Theorem component_restriction_on(DefinitionState *s,Symbol m,Symbol x,Theorem valid){
  Symbol g=get_thm(valid)->x,a=term(require_map_component(s),m,x),op=require_map_restriction_on(s);
  Theorem subset=fact(s,"component-subset",m,x,g),closed=fact(s,"component-closed",m,x,g);
  Theorem all=bool_implications_conjoin(valid,bool_implications_conjoin(subset,closed));
  return fol_rewrite_reverse(all,opened(op,m,a));
}

static Theorem smaller_component_restriction(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,a=term(require_map_component(s),X,Y),card=require_nat_cardinality(s);
  Theorem on=component_restriction_on(s,X,Y,logic_and_left(input));
  Restriction r=restriction(s,X,a,on);
  const MapFields *m=&r.source;
  Theorem tests=logic_and_right(input),proper=logic_and_right(logic_and_right(tests));
  Theorem eligible=apply(fact(s,"map-restriction-eligible",X,a,g),
    bool_implications_conjoin(on,logic_and_left(tests)));
  Theorem rValid=apply(fact(s,"map-restriction-valid",X,a,g),on);
  Theorem carrier=logic_and_left(logic_and_right(rValid));
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",a,m->darts)),bool_implications_conjoin(m->finite,r.inside));
  Theorem inputCard=bool_implications_conjoin(m->finite,bool_implications_conjoin(r.inside,proper));
  Theorem smaller=apply(truth(g,cardinal_truth(s,"finite-proper-subset-cardinality",a,m->darts)),inputCard);
  Theorem next=apply(truth(g,cardinal_truth(s,"finite-cardinality",a,Y)),finite);
  Theorem before=apply(truth(g,cardinal_truth(s,"finite-cardinality",m->darts,Y)),m->finite);
  Theorem rSize=fol_object_congruence(carrier,unary(card,context.Bvar0));
  Theorem newSize=logic_eq_symmetry(chain(rSize,next));
  Theorem change=logic_eq_congruence(sets.In,newSize,logic_eq_symmetry(before));
  return bool_implications_conjoin(eligible,rewrite(smaller,change));
}
