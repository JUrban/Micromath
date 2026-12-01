typedef struct {
  const DiskRegion *v;
  Symbol a,p,outerWord,arc,tail,joined,outside,contour;
  Theorem wordCover,wordInj,wordClink,anchor,terminal,rangeEq,wordEq;
  Theorem arcClink,bridge;
  SimpleWord cycle;
} JoinedContour;

static Symbol contour_word_image(const DiskRegion *v,Symbol word){
  return unary(v->image,unary(v->normal,word));
}

static Theorem joined_path(const JoinedContour *c){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(c->bridge)->x,clink=require_map_clink_path(s),z=boolean.False,b=context.Bvar0;
  Symbol body=four_color_clink_body(s,v->m);
  Theorem a=fol_rewrite(c->wordClink,opened(clink,v->m,c->outerWord));
  Theorem d=fol_rewrite(c->arcClink,opened(clink,v->m,c->arc));
  Theorem law=list(s,"list-concat-path",pair(c->outerWord,c->arc),body,g);
  ThmBody premises=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  ThmBody condition=view(view(premises.y,boolean.And).y,boolean.Impl);
  Theorem left=list(s,"list-last-or-cons",pair(c->a,c->p),z,g);
  Theorem terminal=chain(left,c->terminal);
  Symbol cl=require_map_clink(s),ends=pair(term(v->last,c->outerWord,z),term(v->at,unary(v->normal,c->arc),z));
  Theorem eq=logic_eq_congruence(boolean.Pair,logic_eq_symmetry(terminal),logic_eq_symmetry(c->cycle.head));
  Theorem needed=fol_object_congruence(eq,term(cl,ctx_lift(v->m),b));
  Theorem edge=rewrite(c->bridge,needed);
  Theorem evaluated=fol_evaluate(ends,body),rounded=ite_round_definition(ctx_let(ends,body));
  rounded=proof_trans(proof_trans(rounded,fol_equal(get_thm(rounded)->f,get_thm(evaluated)->out)),evaluated);
  edge=fol_rewrite_reverse(fol_align_conclusion(edge,get_thm(rounded)->f),rounded);
  Theorem bridge=logic_curry(fol_align_conclusion(logic_weaken(both(g,condition.x),edge),condition.y));
  Theorem path=apply(law,bool_implications_conjoin(a,bool_implications_conjoin(d,bridge)));
  Theorem clinked=fol_rewrite_reverse(path,opened(clink,v->m,c->joined));
  return rewrite(clinked,fol_object_congruence(c->wordEq,term(clink,ctx_lift(v->m),b)));
}

static Theorem joined_disjoint(const JoinedContour *c){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->wordCover)->x,A=contour_word_image(v,c->outerWord),B=contour_word_image(v,c->arc);
  Theorem def=set_disjoint_definition(A,B);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem source=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,A));
  Theorem outside=disk_bounded_member(x,A,c->outside,c->wordCover,source);
  Theorem negated=logic_and_right(fol_rewrite(outside,set_difference_membership(x,v->darts,c->contour)));
  Theorem moved=rewrite(negated,fol_object_congruence(logic_eq_symmetry(logic_weaken(h,c->rangeEq)),
    neg(set_in(ctx_lift(x),context.Bvar0))));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(moved,row.y))),def);
}

static Theorem joined_unique(const JoinedContour *c){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(c->wordInj)->x,b=context.Bvar0,inj=require_injective_function(s);
  Theorem law=list(s,"list-concat-injective",pair(c->outerWord,c->arc),Y,g);
  Theorem input=bool_implications_conjoin(c->wordInj,bool_implications_conjoin(c->cycle.unique,joined_disjoint(c)));
  Theorem out=apply(law,input);
  return rewrite(out,fol_object_congruence(c->wordEq,unary(inj,unary(v->normal,b))));
}

static Theorem joined_carrier(const JoinedContour *c){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(c->wordCover)->x,b=context.Bvar0,A=contour_word_image(v,c->outerWord),B=contour_word_image(v,c->arc);
  Theorem all=apply(truth(g,set_subset_transitive(A,c->outside,v->darts)),bool_implications_conjoin(
    c->wordCover,truth(g,set_difference_subset(v->darts,c->contour))));
  Theorem unioned=apply(truth(g,set_union_subset(A,B,v->darts)),bool_implications_conjoin(all,c->cycle.cover));
  Theorem typed=list(s,"list-concat-valid",c->outerWord,c->arc,g);
  Theorem norm=apply(list(s,"to-list-identity",c->joined,Y,g),typed);
  Theorem read=fol_object_congruence(norm,unary(v->image,b));
  Theorem image=chain(read,list(s,"list-concat-image",c->outerWord,c->arc,g));
  image=chain(fol_object_congruence(logic_eq_symmetry(c->wordEq),contour_word_image(v,b)),image);
  Theorem equal=fol_object_congruence(logic_eq_symmetry(image),set_subset(b,ctx_lift(v->darts)));
  return rewrite(unioned,equal);
}

static Theorem joined_order(const JoinedContour *c){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(c->wordCover)->x,z=boolean.False,b=context.Bvar0,na=term(v->at,v->node,c->a);
  Symbol ordered=require_list_ordered_occurrence(s);
  Theorem present=move_set(na,c->anchor,logic_eq_symmetry(c->rangeEq));
  Theorem orderedArc=apply(list(s,"list-ordered-from-head",c->arc,na,g),bool_implications_conjoin(c->cycle.nonempty,present));
  Theorem inTail=apply(list(s,"list-concat-ordered-right",pair(c->p,c->arc),
    pair(term(v->at,unary(v->normal,c->arc),z),na),g),orderedArc);
  Theorem nonempty=set_member_nonempty(unary(v->len,c->arc),z,c->cycle.nonempty);
  Theorem terminal=apply(list(s,"list-concat-right-last",pair(c->p,c->arc),c->a,g),nonempty);
  Theorem same=apply(list(s,"list-last-or-fallback",c->arc,pair(c->a,z),g),nonempty);
  terminal=chain(chain(terminal,same),c->cycle.end);
  Theorem image=fol_object_congruence(terminal,term(v->at,ctx_lift(v->inverse),b));
  Theorem atOpening=chain(c->cycle.head,logic_eq_symmetry(image));
  Theorem reshape=fol_object_congruence(atOpening,term(ordered,ctx_lift(c->tail),pair(b,ctx_lift(na))));
  return rewrite(inTail,reshape);
}

static Theorem disk_return_impossible(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,z=p0(Y),finish=p1(Y);
  Symbol C=term(require_map_disk_contour(s),v->data,z),root=term(v->at,v->inverse,z);
  ContourExterior exterior=contour_exterior(v,C);
  Theorem valid=logic_and_left(given),p=logic_and_right(given),planar=logic_and_left(p);
  Theorem q=logic_and_right(p),simple=logic_and_left(q),r=logic_and_right(q),zRim=logic_and_left(r);
  Theorem past=logic_and_right(r),reached=logic_and_left(past),step=logic_and_right(past);
  Theorem shape=fol_rewrite(reached,exterior_membership(&exterior,finish));
  Theorem exists=logic_and_right(shape),witness=fol_exists_eliminate(exists);
  Symbol data=fol_witness(get_thm(exists)->y,true),a=p0(data),tail=p1(data);
  Theorem extension=logic_and_right(witness);
  Symbol ext=require_map_clink_extension(s);
  ThmBody call=view(get_thm(extension)->y,ext);
  Theorem parts=fol_rewrite(extension,opened(ext,call.x,call.y));
  Theorem region=logic_and_right(logic_and_right(parts)),rest=logic_and_right(region),facts=logic_and_right(rest);

  Theorem hypotheses=bool_implications_conjoin(valid,bool_implications_conjoin(simple,zRim));
  Theorem circle=apply(fact(s,"map-disk-contour-cycle",v->data,z,g),hypotheses);
  Symbol w=fol_witness(get_thm(circle)->y,true),out=term(v->cons,a,tail),cat=require_list_concat(s);
  Symbol newTail=term(cat,tail,w),joined=term(cat,out,w);
  Theorem found=fol_exists_eliminate(circle),wordData=logic_and_right(found);
  SimpleWord cycle=simple_read(require_finite_orbit_path(s),logic_and_left(found));
  Theorem clink=opened(require_map_clink(s),v->m,pair(finish,root));
  ThmBody choices=view(get_thm(clink)->f,boolean.Or);
  Theorem link=fol_rewrite_reverse(logic_or_intro(fol_align_conclusion(step,choices.y),choices.x,true),clink);
  Theorem same=list(s,"list-cons-concat",pair(a,tail),w,g);
  JoinedContour c={.v=v,.a=a,.p=tail,.outerWord=out,.arc=w,.tail=newTail,.joined=joined,
    .outside=exterior.area,.contour=C,.wordCover=logic_and_left(region),.wordInj=logic_and_left(rest),
    .wordClink=logic_and_left(facts),.anchor=logic_and_left(witness),.terminal=logic_and_right(facts),
    .rangeEq=logic_and_left(wordData),.wordEq=same,.arcClink=logic_and_right(wordData),.bridge=link,.cycle=cycle};

  Theorem typed=list(s,"list-concat-valid",tail,w,g),cover=joined_carrier(&c),unique=joined_unique(&c);
  Theorem route=joined_path(&c),order=joined_order(&c);
  Symbol mPath=require_map_moebius_path(s),jordan=require_map_jordan(s),argument=pair(a,newTail);
  Theorem definition=opened(mPath,v->m,argument);
  Theorem payload=bool_implications_conjoin(typed,bool_implications_conjoin(cover,bool_implications_conjoin(unique,bool_implications_conjoin(route,order))));
  Theorem forbidden=fol_rewrite_reverse(fol_align_conclusion(payload,get_thm(definition)->f),definition);
  Theorem separation=apply(fact(s,"map-planar-jordan",v->m,Y,g),bool_implications_conjoin(valid,planar));
  separation=fol_rewrite(separation,opened(jordan,v->m,v->m));
  return apply(fol_all_eliminate(separation,argument),forbidden);
}

static Theorem disk_edge_assemble(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,inside=term(require_map_disk_edge_interior(s),v->m,v->r);
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),planar=logic_and_left(rest),simple=logic_and_right(rest);
  Theorem def=opened(require_closed_under(s),inside,v->edge);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem input=bool_implications_conjoin(logic_weaken(h,valid),bool_implications_conjoin(logic_weaken(h,simple),logic_and_right(logic_assume(h))));
  Theorem contact=apply(fact(s,"map-disk-edge-contact",v->data,x,h),input);
  ThmBody choices=view(get_thm(contact)->y,boolean.Or);
  Symbol good=both(h,choices.x),bad=both(h,choices.y);
  Theorem exists=logic_and_right(logic_assume(bad)),witness=fol_exists_eliminate(exists);
  Symbol point=fol_witness(get_thm(exists)->y,true),z=p0(point),p=p1(point);
  Theorem props=bool_implications_conjoin(logic_weaken(bad,valid),bool_implications_conjoin(logic_weaken(bad,planar),
    bool_implications_conjoin(logic_weaken(bad,simple),witness)));
  Theorem impossible=apply(fact(s,"map-disk-contour-return-impossible",v->data,pair(z,p),bad),props);
  Theorem out=fol_align_conclusion(logic_and_right(logic_assume(good)),row.y);
  Theorem cases=logic_or_cases(contact,out,disk_false(impossible,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(cases)),def);
}

static Theorem snip_jordan_return(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool closed=!strcmp(name,"map-disk-edge-closed");
  if(closed){
    (void)four_color_finitary_fact(s,"map-disk-edge-contact",X,Y);
    (void)four_color_finitary_fact(s,"map-disk-contour-return-impossible",X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-disk-contour-cycle",X,Y);
    (void)four_color_finitary_fact(s,"map-planar-jordan",X,Y);
    const char *const lists[]={"list-last-or-cons","list-concat-path","list-cons-concat","list-concat-injective","list-concat-image",
      "list-concat-valid","list-ordered-from-head","list-concat-ordered-right","list-concat-right-last","list-last-or-fallback","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }
  FolOperator ops[]={{require_map_disk_edge_interior(s),0,2},{require_map_disk_contour(s),0,2},{require_map_disk_contour_step(s),0,2},
    {require_map_contour_exterior_reach(s),0,2},{require_finite_orbit_path(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_list_cons(s),0,2},{require_list_concat(s),0,2},{require_list_last_or(s),0,2},
    {require_is_list(s),0,1},{require_injective_function(s),0,1},{require_map_clink_extension(s),0,2},
    {require_map_clink_path(s),0,2},{require_map_clink(s),0,2},{require_list_ordered_occurrence(s),0,2},{require_list_path(s),2,2},
    {require_map_moebius_path(s),0,2},{require_map_jordan(s),0,1},{require_select(s),2,2},
    {require_closed_under(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x);
  Theorem result=closed?disk_edge_assemble(&v,given):disk_return_impossible(&v,given);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
