static Theorem short_hom_empty_close(const OccurrenceHomRing *c,Symbol root,Theorem minimal,Theorem hom,Theorem no,Theorem empty){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(empty)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,hom),empty);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,minimal),data));
  Theorem close=apply(fact(s,"embedding-occurs-empty-hom-ring-close",X,root,g),guard);
  return logic_contradiction(close,fol_align_conclusion(logic_weaken(g,no),neg(get_thm(close)->y)),boolean.False);
}

static Theorem short_hom_pentagon_close(const OccurrenceHomRing *c,Symbol root,Theorem minimal,Theorem hom,Theorem no,Theorem five,Theorem one){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(one)->x,a=v->target,z=boolean.False,inner=require_map_disk_face_interior(s),face=require_map_face_orbit(s);
  Symbol area=term(inner,a,c->image),test=eq_value(area,z),h=both(g,test),k=both(g,neg(test));
  Theorem cases=truth(g,boolean_tautology(term(boolean.Or,test,neg(test)),1,&test));
  Theorem none=short_hom_empty_close(c,root,minimal,hom,no,logic_and_right(logic_assume(h)));
  Symbol point=set_nonempty_witness(area),u=fol_witness(get_thm(one)->y,true);
  Theorem member=apply(truth(k,set_nonempty_member(area)),logic_and_right(logic_assume(k)));
  Theorem inside=logic_and_left(fol_rewrite(member,hom_strict_at(c,point)));
  Theorem def=opened(require_map_disk_node_region(s),a,c->image);
  Theorem live=logic_and_left(fol_rewrite(inside,occurrence_select_member(s,def,point)));
  Theorem witness=fol_exists_eliminate(logic_weaken(k,one));
  Theorem raw=move_set(point,member,chain(witness,exact(k,occurrence_face_view(&v->next,u))));
  Theorem label=occurrence_face_equal(&v->next,u,point,raw);
  Theorem full=chain(chain(chain(witness,exact(k,occurrence_face_view(&v->next,u))),label),exact(k,proof_symm(occurrence_face_view(&v->next,point))));
  full=fol_align_conclusion(full,eq_value(area,term(face,a,point)));
  Theorem data=bool_implications_conjoin(logic_weaken(k,hom),bool_implications_conjoin(logic_weaken(k,five),bool_implications_conjoin(live,full)));
  Theorem guard=bool_implications_conjoin(logic_weaken(k,v->occurs),bool_implications_conjoin(logic_weaken(k,minimal),data));
  Theorem closure=apply(fact(s,"embedding-occurs-pentagon-hom-ring-close",X,pair(root,point),k),guard);
  Theorem impossible=logic_contradiction(closure,fol_align_conclusion(logic_weaken(k,no),neg(get_thm(closure)->y)),z);
  return logic_or_cases(cases,none,impossible);
}

static Theorem occurrence_short_hom_close(const OccurrenceFaces *v,Theorem minimal,Theorem hom,Theorem size,Theorem no){
  DefinitionState *s=v->s;Symbol g=v->g;
  Theorem data=bool_implications_conjoin(hom,bool_implications_conjoin(no,size));
  Theorem given=bool_implications_conjoin(v->occurs,bool_implications_conjoin(minimal,data));
  Theorem oriented=apply(fact(s,"embedding-occurs-short-hom-ring-side",X,Y,g),given);
  Symbol root=fol_witness(get_thm(oriented)->y,true);
  OccurrenceHomRing c=occurrence_hom_ring(v,p0(root),p1(root));
  Theorem witness=fol_exists_eliminate(oriented),other=logic_and_right(witness),newHom=logic_and_left(witness),newNo=logic_and_left(other);
  Theorem shape=logic_and_right(other);
  ThmBody ways=view(get_thm(shape)->y,boolean.Or);
  Symbol a=both(g,ways.x),b=both(g,ways.y);
  Theorem empty=short_hom_empty_close(&c,root,minimal,newHom,newNo,logic_and_right(logic_assume(a)));
  Theorem pentagon=logic_and_right(logic_assume(b));
  Theorem five=short_hom_pentagon_close(&c,root,minimal,newHom,newNo,logic_and_left(pentagon),logic_and_right(pentagon));
  return logic_or_cases(shape,empty,five);
}
