typedef struct {
  ContourExterior exterior;
  Symbol k,unionSet,wordRange;
  Theorem values,contourClosed,wordBound;
} DiskContourExit;

static Theorem snip_disk_link_parts(const DiskRegion *v,Symbol x,Symbol y,Theorem diskLink){
  DefinitionState *s=v->s;
  Symbol diskOp=require_map_disk_link(s),clinkOp=require_map_clink(s);
  ThmBody call=view(get_thm(diskLink)->y,diskOp);
  Theorem parts=fol_rewrite(diskLink,opened(diskOp,call.x,call.y));
  Theorem clink=logic_and_right(parts);
  ThmBody old=view(get_thm(clink)->y,clinkOp);
  Theorem actual=opened(clinkOp,old.x,old.y),needed=opened(clinkOp,v->m,pair(x,y));
  Theorem conversion=proof_trans(proof_trans(actual,fol_equal(get_thm(actual)->f,get_thm(needed)->f)),proof_symm(needed));
  return bool_implications_conjoin(logic_and_left(parts),fol_rewrite(clink,conversion));
}

static Theorem exterior_or_contour(const DiskContourExit *d,Symbol x,Theorem member,bool exterior){
  const ContourExterior *c=&d->exterior;
  Symbol other=set_in(x,exterior?c->contour:c->reached);
  Theorem equation=set_union2_membership(x,c->contour,c->reached);
  Theorem proof=logic_or_intro(member,other,exterior);
  return fol_rewrite_reverse(fol_align_conclusion(proof,get_thm(equation)->f),equation);
}

static Theorem exterior_anchored_contact(const DiskContourExit *d,Symbol x,Symbol y,Theorem xIn,Theorem cIn,
                                         Theorem off,Theorem offRim,Theorem clink){
  const ContourExterior *c=&d->exterior;
  const DiskRegion *v=c->v;
  Symbol g=get_thm(xIn)->x,ny=term(v->at,v->node,y),fx=term(v->at,v->face,x);
  Theorem values=apply(fol_all_eliminate(logic_weaken(g,d->values),x),xIn);
  Theorem face=apply(logic_and_right(values),offRim);
  Theorem next=move_point(c->contour,snip_closed_value(v,c->contour,d->k,x,d->contourClosed,cIn),face);
  Theorem definition=opened(require_map_clink(v->s),v->m,pair(x,y));
  ThmBody arms=view(get_thm(definition)->f,boolean.Or);
  Theorem alternatives=fol_rewrite(fol_align_conclusion(clink,get_thm(definition)->out),definition);
  Symbol a=both(g,arms.x),b=both(g,arms.y);
  Theorem inverse=fol_align_conclusion(logic_and_right(logic_assume(a)),eq_value(ny,x));
  Theorem welcome=move_point(c->contour,logic_weaken(a,cIn),logic_eq_symmetry(inverse));
  Theorem reaches=fol_align_conclusion(logic_and_right(logic_assume(b)),eq_value(fx,y));
  Theorem wrong=move_point(c->contour,logic_weaken(b,next),reaches);
  Theorem impossible=logic_contradiction(wrong,fol_align_conclusion(logic_weaken(b,off),neg(get_thm(wrong)->y)),set_in(ny,c->contour));
  return logic_or_cases(alternatives,welcome,impossible);
}

static Theorem disk_exterior_link(const DiskContourExit *d,Symbol x,Symbol y,Theorem inX,Theorem inY,
                                  Theorem from,Theorem diskLink){
  const ContourExterior *c=&d->exterior;
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(diskLink)->x,test=set_in(y,c->contour),on=both(g,test),off=both(g,neg(test));
  Theorem already=exterior_or_contour(d,y,logic_and_right(logic_assume(on)),false);
  Theorem away=logic_and_right(logic_assume(off));
  Theorem def=set_difference_membership(y,v->darts,c->contour);
  Theorem outer=bool_implications_conjoin(logic_weaken(off,inY),away);
  outer=fol_rewrite_reverse(fol_align_conclusion(outer,get_thm(def)->f),def);
  Theorem parts=snip_disk_link_parts(v,x,y,logic_weaken(off,diskLink));
  Theorem outside=logic_and_left(parts),clink=logic_and_right(parts);
  Theorem choices=fol_rewrite(logic_weaken(off,from),set_union2_membership(x,c->contour,c->reached));
  Symbol fromC=both(off,set_in(x,c->contour)),fromExterior=both(off,set_in(x,c->reached));

  Theorem atC=logic_and_right(logic_assume(fromC));
  Theorem anchor=exterior_anchored_contact(d,x,y,logic_weaken(fromC,inX),atC,logic_weaken(fromC,away),
    logic_weaken(fromC,outside),logic_weaken(fromC,clink));
  Theorem left=apply(fact(s,"map-contour-exterior-seed",pair(v->m,c->contour),y,fromC),
    bool_implications_conjoin(logic_weaken(fromC,outer),anchor));
  Theorem right=apply(fact(s,"map-contour-exterior-step",pair(v->m,c->contour),pair(x,y),fromExterior),
    bool_implications_conjoin(logic_and_right(logic_assume(fromExterior)),
      bool_implications_conjoin(logic_weaken(fromExterior,outer),logic_weaken(fromExterior,clink))));
  Theorem exit=exterior_or_contour(d,y,logic_or_cases(choices,left,right),true);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),already,exit);
}

static Theorem disk_exterior_rows(const DiskContourExit *d,Symbol all){
  const DiskRegion *v=d->exterior.v;
  Symbol g=get_thm(d->wordBound)->x,p=fol_witness(all,false),x=p0(p),y=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x);
  Theorem a=logic_extract(k,row.x),b=logic_and_right(a);
  Theorem first=disk_bounded_member(x,d->wordRange,v->darts,d->wordBound,logic_and_left(a));
  Theorem second=disk_bounded_member(y,d->wordRange,v->darts,d->wordBound,logic_and_left(b));
  Theorem result=disk_exterior_link(d,x,y,first,second,logic_and_right(b),logic_and_right(logic_assume(k)));
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,step.y))));
}

static Theorem disk_exterior_witness(const DiskContourExit *d0,Symbol x,Theorem member,Theorem rimCover,Theorem rimBounds){
  DiskContourExit d=*d0;
  const ContourExterior *c=&d.exterior;
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,b=context.Bvar0,z=boolean.False;
  Theorem parts=fol_rewrite(member,disk_membership(v,x));
  Theorem exists=logic_and_right(parts),witness=fol_exists_eliminate(exists);
  Symbol witnessData=fol_witness(get_thm(exists)->y,true),a=p0(witnessData),p=p1(witnessData);
  Symbol seed=term(v->at,v->inverse,a),w=term(v->cons,seed,p),norm=unary(v->normal,w);
  d.wordRange=unary(v->image,norm);
  Theorem root=logic_and_left(witness),track=logic_and_right(witness),pathData=logic_and_right(track);
  Theorem typed=list(s,"list-cons-valid",seed,p,g);
  Theorem normalized=apply(list(s,"to-list-identity",w,Y,g),typed);
  Theorem image=fol_object_congruence(logic_eq_symmetry(normalized),unary(v->image,b));
  d.wordBound=rewrite(logic_and_left(track),fol_object_congruence(image,set_subset(b,ctx_lift(v->darts))));
  Theorem aIn=disk_bounded_member(a,v->rim,v->darts,rimBounds,root);
  Theorem aContour=disk_bounded_member(a,v->rim,c->contour,rimCover,root);
  Theorem seedIn=snip_closed_value(v,c->contour,d.k,a,d.contourClosed,aContour);
  Theorem step=apply(fol_all_eliminate(logic_weaken(g,d.values),a),aIn);
  seedIn=move_point(c->contour,seedIn,apply(logic_and_left(step),root));
  Theorem head=chain(fol_object_congruence(normalized,term(v->at,b,z)),list(s,"list-cons-head",seed,p,g));
  Theorem start=exterior_or_contour(&d,seed,seedIn,false);
  start=move_point(d.unionSet,start,logic_eq_symmetry(head));
  Theorem law=list(s,"list-path-closed-range",pair(w,d.unionSet),v->predicate,g);
  Symbol condition=view(get_thm(law)->y,boolean.Impl).x;
  Symbol all=view(view(condition,boolean.And).y,boolean.And).y;
  Theorem rows=disk_exterior_rows(&d,all);
  Theorem range=apply(law,bool_implications_conjoin(logic_and_left(pathData),bool_implications_conjoin(start,rows)));

  Theorem len=list(s,"list-cons-length",seed,p,g);
  Theorem zero=truth(g,proof_symm(four_color_zero_successor_member(s,unary(v->len,p))));
  zero=move_set(z,zero,logic_eq_symmetry(len));
  Theorem nonempty=set_member_nonempty(unary(v->len,w),z,zero);
  Theorem last=apply(list(s,"list-last-or-member",w,z,g),nonempty);
  last=move_point(d.wordRange,last,logic_and_right(pathData));
  return disk_bounded_member(x,d.wordRange,d.unionSet,range,last);
}

static Theorem disk_node_contour_exit(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const rules[]={"map-disk-contour-ring-cover","map-disk-contour-values","map-contour-exterior-seed","map-contour-exterior-step"};
  for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)four_color_finitary_fact(s,rules[i],X,Y);
  const char *const lists[]={"list-path-closed-range","list-cons-head","list-cons-valid","list-cons-length","to-list-identity","list-last-or-member"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)four_color_zero_successor_member(s,X);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_link(s),0,2},{require_map_clink(s),0,2},
    {require_map_disk_contour(s),0,2},{require_map_disk_contour_step(s),0,2},{require_map_contour_exterior_reach(s),0,2},
    {require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_list_length(s),0,1},
    {require_list_cons(s),0,2},{require_closed_under(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_is_list(s),0,1},{require_list_path(s),2,2},{require_select(s),2,2},
    {require_natural_successor(s),0,1},{require_list_last_or(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol g=rule.x,contour=term(require_map_disk_contour(s),v.data,Y),k=term(require_map_disk_contour_step(s),v.m,v.r);
  ContourExterior exterior=contour_exterior(&v,contour);
  Symbol unionSet=set_union2(contour,exterior.reached),x=set_subset_witness(v.region,unionSet),h=both(g,set_in(x,v.region));
  Theorem given=logic_assume(g),valid=logic_and_left(given),simple=logic_and_left(logic_and_right(given));
  Theorem contourData=apply(fact(s,"map-disk-contour-ring-cover",v.data,Y,g),given);
  Theorem bound=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v.m,v.r));
  Theorem rows=apply(fact(s,"map-disk-contour-values",v.data,Y,g),valid);
  DiskContourExit d={.exterior=exterior,.k=k,.unionSet=unionSet,.values=logic_and_right(rows),
    .contourClosed=logic_and_left(logic_and_right(contourData))};
  Theorem member=disk_exterior_witness(&d,x,logic_and_right(logic_assume(h)),
    logic_and_right(logic_and_right(contourData)),logic_and_left(bound));
  Theorem result=fol_align_conclusion(set_subset_intro(v.region,unionSet,logic_curry(member)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
