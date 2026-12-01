typedef struct {
  ContourExterior exterior;
  Symbol wordRange,end,permitted;
  Theorem cover;
  SimpleWord path;
} ExteriorFace;

static Theorem exterior_face_step(const ExteriorFace *a,Symbol x,Symbol y,Theorem here,Theorem toPath,Theorem link){
  const ContourExterior *c=&a->exterior;
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(link)->x,test=eq_value(y,a->end),on=both(g,test),off=both(g,neg(test));
  Symbol stop=set_singleton(a->end);
  Theorem ending=fol_rewrite_reverse(logic_and_right(logic_assume(on)),set_singleton_membership(y,a->end));
  Theorem terminal=snip_join_member(y,c->reached,stop,ending,true);
  Theorem bounded=disk_bounded_member(y,a->wordRange,a->permitted,a->cover,logic_weaken(off,toPath));
  Theorem exterior=snip_join_before_endpoint(y,c->area,a->end,bounded,logic_and_right(logic_assume(off)));
  Theorem def=opened(require_map_clink(s),v->m,pair(x,y));
  ThmBody shape=view(get_thm(def)->f,boolean.Or);
  Theorem face=logic_or_intro(fol_align_conclusion(logic_weaken(off,link),shape.y),shape.x,true);
  Theorem clink=fol_rewrite_reverse(face,def);
  Theorem movement=bool_implications_conjoin(logic_weaken(off,here),bool_implications_conjoin(exterior,clink));
  Theorem advanced=apply(fact(s,"map-contour-exterior-step",pair(v->m,c->contour),pair(x,y),off),movement);
  Theorem reached=snip_join_member(y,c->reached,stop,advanced,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),terminal,reached);
}

static Theorem exterior_face_rows(const ExteriorFace *a,Symbol all){
  const ContourExterior *c=&a->exterior;
  const DiskRegion *v=c->v;
  Symbol g=get_thm(a->cover)->x,b=context.Bvar0,p=fol_witness(all,false),x=p0(p),y=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x);
  Theorem input=logic_extract(k,row.x),after=logic_and_right(input),property=logic_and_right(after);
  Theorem away=fol_object_congruence(logic_weaken(k,a->path.end),neg(eq_value(ctx_lift(x),b)));
  Theorem distinct=rewrite(logic_and_right(property),away);
  Theorem here=snip_join_before_endpoint(x,c->reached,a->end,logic_and_left(property),distinct);
  Theorem link=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(v->at,v->face,x),y));
  Theorem reached=exterior_face_step(a,x,y,here,logic_and_left(after),link);
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(reached,step.y))));
}

static Theorem exterior_face_return(const ContourExterior *c,Theorem given,Symbol goal){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,z=boolean.False,data=p1(Y),space=pair(p0(Y),v->face);
  Symbol start=p0(data),end=p0(p1(data)),word=p1(p1(data)),image=unary(v->image,unary(v->normal,word));
  Symbol stop=set_singleton(end),allowed=set_union2(c->area,stop),reach=set_union2(c->reached,stop);
  Theorem path=logic_and_left(given),rest=logic_and_right(given),last=logic_and_right(rest);
  SimpleWord p=simple_read(require_finite_orbit_path(s),path);
  ExteriorFace arc={.exterior=*c,.wordRange=image,.end=end,.permitted=allowed,.cover=logic_and_left(rest),.path=p};
  Theorem initial=snip_join_member(start,c->reached,stop,logic_and_left(last),false);
  initial=move_point(reach,initial,logic_eq_symmetry(p.head));
  Symbol predicate=eq_value(term(v->at,ctx_lift(v->face),p0(b)),p1(b));
  Theorem walk=list(s,"list-simple-path-closed-range",pair(word,reach),predicate,g);
  Symbol input=view(get_thm(walk)->y,boolean.Impl).x;
  Symbol all=view(view(view(input,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem steps=exterior_face_rows(&arc,all);
  Theorem fact0=bool_implications_conjoin(p.unique,bool_implications_conjoin(p.path,bool_implications_conjoin(initial,steps)));
  Theorem covered=apply(walk,fact0);

  Theorem nonempty=set_member_nonempty(unary(v->len,word),z,p.nonempty);
  Theorem endMember=move_point(image,apply(list(s,"list-last-or-member",word,z,g),nonempty),p.end);
  Theorem facts=bool_implications_conjoin(path,bool_implications_conjoin(endMember,logic_and_right(last)));
  Theorem predecessor=apply(fact(s,"orbit-simple-path-predecessor",space,pair(data,end),g),facts);
  Symbol x=fol_witness(get_thm(predecessor)->y,true);
  Theorem witness=fol_exists_eliminate(predecessor),values=logic_and_right(witness);
  Theorem in=disk_bounded_member(x,image,reach,covered,logic_and_left(witness));
  Theorem before=snip_join_before_endpoint(x,c->reached,end,in,logic_and_left(values));
  return fol_exists_intro(goal,x,bool_implications_conjoin(before,logic_and_right(values)));
}

static Theorem snip_exterior_face_return(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-contour-exterior-step",X,Y);
  (void)four_color_finitary_fact(s,"orbit-simple-path-predecessor",X,Y);
  (void)list_truth(s,"list-simple-path-closed-range",X,Y);
  (void)list_truth(s,"list-last-or-member",X,Y);
  FolOperator ops[]={{require_map_contour_exterior_reach(s),0,2},{require_select(s),2,2},
    {require_map_darts(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_map_clink(s),0,2},
    {require_finite_orbit_path(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_list_path(s),2,2},{require_list_last_or(s),0,2},{require_function_image(s),0,1},
    {require_is_list(s),0,1},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),boolean.False);
  ContourExterior c=contour_exterior(&v,p1(X));
  Theorem result=fol_align_conclusion(exterior_face_return(&c,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
