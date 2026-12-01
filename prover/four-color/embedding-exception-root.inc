static Theorem exceptional_only_central(const ExceptionalRing *c,Theorem inside){
  Symbol g=get_thm(inside)->x,x=set_subset_witness(c->tailRim,c->central),h=both(g,set_in(x,c->tailRim));
  Theorem fields=exceptional_tail_fields(c,x,logic_and_right(logic_assume(h)));
  Theorem hit=fol_align_conclusion(logic_and_right(fields),set_in(x,c->central));
  return set_subset_intro(c->tailRim,c->central,logic_curry(hit));
}

static Theorem exceptional_root_pack(const OccurrenceFaces *v,Symbol goal,Symbol head,Symbol tail,Theorem simple,
    Theorem bad,Theorem central,Theorem inside){
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,b=context.Bvar0,norm=require_to_list(s),w=unary(norm,tail),m=v->source;
  Symbol image=require_function_image(s);
  Theorem normalized=truth(g,list_truth(s,"list-cons-normalized",head,tail));
  Theorem toRoot=logic_eq_symmetry(normalized);
  Theorem same=fol_object_congruence(toRoot,term(require_map_simple_rlink_ring(s),ctx_lift(m),b));
  Theorem new=rewrite(simple,same);
  Symbol carrier=term(require_map_disk_node_region(s),ctx_lift(m),b);
  Theorem keep=fol_object_congruence(toRoot,set_subset(carrier,ctx_lift(v->kernel)));
  Theorem retained=rewrite(inside,keep);
  Theorem idempotent=truth(g,list_truth(s,"to-list-idempotent",tail,Y));
  Theorem tailSet=fol_object_congruence(logic_eq_symmetry(idempotent),set_subset(unary(image,b),ctx_lift(occurrence_central_set(v))));
  Theorem values=rewrite(central,tailSet);
  Theorem typed=truth(g,list_truth(s,"to-list-valid",tail,Y));
  Theorem payload=bool_implications_conjoin(typed,bool_implications_conjoin(new,bool_implications_conjoin(bad,
    bool_implications_conjoin(values,retained))));
  return fol_exists_intro(goal,pair(head,w),payload);
}

static Theorem exceptional_root_tail(const ExceptionalRing *c,Symbol head,Symbol tail,Symbol reverseRange,
    Theorem rim,Theorem headEq,Theorem other,Theorem headOff){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(rim)->x,b=context.Bvar0,norm=require_to_list(s),image=require_function_image(s);
  Symbol tailSet=unary(image,unary(norm,tail)),one=set_singleton(head),word=term(require_list_cons(s),head,tail);
  Symbol x=set_subset_witness(tailSet,c->central),h=both(g,set_in(x,tailSet)),equal=eq_value(x,c->mate),local=both(h,equal);
  Theorem known=logic_and_right(logic_assume(h));
  Theorem inject=logic_weaken(local,headEq);
  Theorem has=chain(logic_and_right(logic_assume(local)),logic_eq_symmetry(inject));
  Theorem conflict=rewrite(logic_weaken(local,known),logic_eq_argument(sets.In,has,tailSet,false));
  Theorem absent=fol_align_conclusion(logic_weaken(local,headOff),neg(get_thm(conflict)->y));
  Theorem bad=logic_contradiction(conflict,absent,boolean.False);
  Theorem different=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,equal,boolean.False),neg(equal),1,&equal));
  Theorem typed=truth(h,list_truth(s,"list-cons-valid",head,tail));
  Theorem align=apply(truth(h,list_truth(s,"to-list-identity",word,Y)),typed);
  Theorem contents=chain(fol_object_congruence(align,unary(image,b)),exact(h,list_cons_image(s,head,tail)));
  Theorem unioned=fol_rewrite_reverse(logic_or_intro(known,set_in(x,one),true),set_union2_membership(x,one,tailSet));
  Theorem bound=move_set(x,unioned,chain(logic_eq_symmetry(contents),logic_weaken(h,rim)));
  bound=fol_align_conclusion(bound,set_in(x,reverseRange));
  Theorem data=bool_implications_conjoin(bound,different);
  Theorem member=apply(fol_all_eliminate(logic_weaken(h,other),x),data);
  return set_subset_intro(tailSet,c->central,logic_curry(fol_align_conclusion(member,set_in(x,c->central))));
}

static Theorem exceptional_root_reverse(const ExceptionalRing *c,Symbol goal,Symbol reverse,Theorem valid,
    Theorem typed,Theorem size,Theorem simple,Theorem bad,Theorem other,Theorem included){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(included)->x,b=context.Bvar0,zero=boolean.False,len=require_list_length(s),norm=require_to_list(s),m=v->source;
  Symbol image=require_function_image(s),length=unary(len,reverse),head=term(require_list_last_or(s),reverse,zero);
  Symbol tail=term(require_list_prefix(s),reverse,set_bigunion(length)),next=require_natural_successor(s);
  Symbol oldN=unary(len,c->tail);
  Theorem actual=truth(g,list_truth(s,"list-cons-length",c->start,c->tail));
  Theorem normalSize=truth(g,list_truth(s,"list-length-normalized",c->word,Y));
  Theorem active=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,oldN))),set_in(zero,unary(next,oldN)));
  Theorem oldActive=move_set(zero,active,logic_eq_symmetry(chain(normalSize,actual)));
  Theorem newActive=move_set(zero,oldActive,logic_eq_symmetry(size));
  Theorem inputs=bool_implications_conjoin(valid,bool_implications_conjoin(typed,bool_implications_conjoin(simple,newActive)));
  Theorem result=apply(fact(s,"map-rlink-ring-root-at-last",pair(m,reverse),Y,g),inputs);
  Theorem data=logic_and_right(result),range=logic_and_left(data),rest=logic_and_right(data);
  Theorem sameSide=logic_and_left(rest),absent=logic_and_right(rest);
  Theorem last=apply(fact(s,"ring-mirror-last",m,c->word,g),oldActive);
  Theorem from=truth(g,list_truth(s,"list-cons-valid",c->start,c->tail));
  Theorem fixed=apply(truth(g,list_truth(s,"to-list-identity",c->word,Y)),from);
  Theorem at=fol_object_congruence(fixed,term(v->at,b,ctx_lift(zero)));
  Theorem value=chain(at,truth(g,list_truth(s,"list-cons-head",c->start,c->tail)));
  Theorem moved=fol_object_congruence(value,term(v->at,ctx_lift(c->edges.edge[0]),b));
  Theorem headEq=chain(last,moved);
  Symbol view=neg(set_in(b,ctx_lift(c->central)));
  Theorem own=rewrite(bad,fol_object_congruence(logic_eq_symmetry(headEq),view));
  Theorem covered=exceptional_root_tail(c,head,tail,unary(image,unary(norm,reverse)),range,headEq,other,absent);
  Theorem disk=rewrite(included,fol_object_congruence(logic_eq_symmetry(sameSide),set_subset(b,ctx_lift(v->kernel))));
  return exceptional_root_pack(v,goal,head,tail,logic_and_left(result),own,covered,disk);
}
