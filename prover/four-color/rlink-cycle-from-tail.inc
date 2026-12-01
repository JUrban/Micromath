static Theorem short_cycle_tail_unique(const RlinkShortening *v,Symbol tail,Theorem unique,Theorem absent){
  Symbol g=get_thm(unique)->x,b=context.Bvar0,cls=classes(v,tail),head=face(v,v->start);
  Symbol full=word(v,tail),new=classes(v,full),old=term(v->cons,head,cls);
  Theorem facts=bool_implications_conjoin(unique,absent);
  Theorem simple=rewrite(facts,logic_eq_symmetry(list(v,"list-cons-injective",head,cls,g)));
  Theorem view=fol_align_conclusion(list(v,"list-map-cons",pair(v->start,tail),v->faceBody,g),eq_value(new,old));
  Theorem typed=list(v,"list-map-valid",full,v->faceBody,g);
  Theorem round=word_normal(v,new,typed);
  Theorem eq=fol_object_congruence(logic_eq_symmetry(chain(round,view)),unary(v->inj,b));
  return rewrite(simple,eq);
}

static Theorem short_cycle_tail_ring(const RlinkShortening *v,Symbol tail,Theorem live,Theorem range,
    Theorem path,Theorem unique,Theorem absent,Theorem close){
  Symbol g=get_thm(live)->x,b=context.Bvar0,full=word(v,tail),zero=boolean.False;
  Theorem end=list(v,"list-last-or-cons",pair(v->start,tail),zero,g);
  Theorem closeView=term(v->link,ctx_lift(v->map),pair(b,ctx_lift(v->start)));
  Theorem link=rewrite(close,fol_object_congruence(logic_eq_symmetry(end),closeView));
  Theorem cycle=short_snoc_cycle(v,tail,path,link);
  Theorem before=short_word_cover(v,tail,live,range);
  Theorem newTyped=list(v,"list-cons-valid",v->start,tail,g);
  Theorem fixed=word_normal(v,full,newTyped);
  Theorem normalizeCons=list(v,"list-cons-normalized",v->start,tail,g);
  Theorem normalized=chain(normalizeCons,logic_eq_symmetry(fixed));
  Theorem covered=rewrite(before,fol_object_congruence(normalized,set_subset(unary(v->range,b),ctx_lift(v->darts))));
  Theorem classMap=short_cycle_tail_unique(v,tail,unique,absent);
  return short_ring_from_cycle(v,full,covered,classMap,cycle);
}

Theorem four_color_rlink_cycle_from_tail(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const deps[]={"list-cons-injective","list-map-cons","list-map-valid","to-list-identity",
    "list-last-or-cons","list-cycle-path","list-cons-valid","list-cons-head","list-cons-normalized","to-list-idempotent",
    "list-length-normalized"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)list_truth(s,deps[i],X,Y);
  (void)list_cons_image(s,X,Y);
  Symbol b=context.Bvar0,m=p0(X),op=require_map_rlink(s),orb=require_map_face_orbit(s);
  RlinkShortening v={.s=s,.map=m,.start=p1(X),.darts=unary(require_map_darts(s),m),.link=op,.orbit=orb,
    .body=term(op,ctx_lift(m),b),.faceBody=term(orb,ctx_lift(m),b),.mapList=require_list_map(s),.norm=require_to_list(s),
    .len=require_list_length(s),.at=require_graph_apply(s),.inj=require_injective_function(s),.cons=require_list_cons(s),
    .last=require_list_last_or(s),.range=require_function_image(s),.listPath=require_list_path(s)};
  FolOperator ops[]={{v.mapList,2,2},{v.norm,0,1},{v.len,0,1},{v.at,0,2},{v.inj,0,1},{op,0,2},{orb,0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_list_cycle(s),2,2},{require_function_graph(s),2,2},
    {require_natural_successor(s),0,1},{v.range,0,1},{require_map_darts(s),0,1},{require_is_list(s),0,1},
    {v.cons,0,2},{v.last,0,2},{v.listPath,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),b1=logic_and_right(given),b2=logic_and_right(b1),b3=logic_and_right(b2),b4=logic_and_right(b3);
  Theorem result=short_cycle_tail_ring(&v,Y,logic_and_left(given),logic_and_left(b1),logic_and_left(b2),
    logic_and_left(b3),logic_and_left(b4),logic_and_right(b4));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
