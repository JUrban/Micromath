typedef struct {
  DefinitionState *s;
  Symbol occurs,minimal,kernel,edge,face,at,typed,len,norm,range,cons,path,link,last,map,inj,tail,six;
} Fullness;

typedef struct {
  const Fullness *spec;
  const OccurrenceFaces *v;
  const OccurrenceHomRing *c;
  Symbol occ,x,y,ex,w,faceBody;
  Theorem xIn,yIn,minimal,image,typed,small,support,path,end,denied;
  CentralEdge edges;
} FullnessPath;

static Symbol fullness_done(const Fullness *f,Symbol occ,Symbol points){
  Symbol m=p0(p0(occ)),x=p0(points),y=p1(points),ex=term(f->at,unary(f->edge,m),x);
  return eq_value(ex,y);
}

static Symbol fullness_guard(const Fullness *f,Symbol occ,Symbol points,Symbol p,Symbol limit){
  Symbol left=p0(occ),right=p1(occ),m=p0(left),a=p0(right),h=p1(right),x=p0(points),y=p1(points),b=context.Bvar0;
  Symbol K=term(f->kernel,m,p1(left)),ex=term(f->at,unary(f->edge,m),x),hx=term(f->at,h,x),hy=term(f->at,h,y);
  Symbol fake=eq_value(term(f->at,unary(f->edge,a),hx),hy),n=unary(f->len,p),range=unary(f->range,unary(f->norm,p));
  Symbol path=term(f->path,term(f->cons,ex,p),term(f->link,ctx_lift(m),b));
  Symbol actual=both(unary(f->typed,p),both(set_in(n,limit),both(set_subset(range,K),both(path,eq_value(term(f->last,p,ex),y)))));
  return both(term(f->occurs,left,right),both(unary(f->minimal,a),both(set_in(x,K),both(set_in(y,K),both(fake,actual)))));
}

static Symbol fullness_claim(const Fullness *f,Symbol n){
  Symbol b=context.Bvar0,occ=p0(b),points=p0(p1(b)),p=p1(p1(b));
  Symbol guard=fullness_guard(f,occ,points,p,ctx_lift(f->six)),size=eq_value(unary(f->len,p),ctx_lift(n));
  Symbol wrong=both(guard,neg(fullness_done(f,occ,points)));
  return quant_all_implies(both(size,wrong),boolean.False);
}

static Theorem fullness_image_liveness(const FullnessPath *p,Symbol x,Theorem in){
  const OccurrenceFaces *v=p->v;Symbol g=get_thm(in)->x;
  Theorem fields=apply(fact(v->s,"embedding-occurs-kernel-face-step",p->occ,x,g),bool_implications_conjoin(logic_weaken(g,v->occurs),in));
  return logic_and_left(fields);
}

static Theorem fullness_ambient_mate(const FullnessPath *p,Theorem xLive){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0,hx=hom_image(c,p->x);
  Theorem returns=occurrence_edge_returns(&p->edges,1,hx,xLive);
  Theorem image=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,p->image)),term(v->at,ctx_lift(p->edges.edge[1]),b));
  return chain(image,returns);
}

static Theorem fullness_positive(const FullnessPath *p,Symbol g){
  const Fullness *f=p->spec;Symbol z=boolean.False,n=unary(f->len,p->w),t=eq_value(n,z),h=both(g,t);
  Theorem last=opened(f->last,p->w,p->ex);ThmBody selection=view(get_thm(last)->f,conditional.Ite),values=view(selection.y,boolean.Pair);
  Symbol condition=selection.x,a=values.x,b=values.y;
  Theorem chosen=proof_trans(ite_same_then(condition,a,b,a),ite_diagonal(condition,a));
  ConditionalEquation select=conditional_selection(condition,ite(condition,a,b),a,chosen);
  Theorem branch=conditional_predicate_with_round(select,logic_proposition(condition));
  Theorem fixed=apply(truth(h,branch),fol_align_conclusion(logic_and_right(logic_assume(h)),condition));
  Theorem equality=chain(logic_eq_symmetry(chain(exact(h,last),fixed)),logic_weaken(h,p->end));
  Theorem refused=fol_align_conclusion(logic_weaken(h,p->denied),neg(get_thm(equality)->y));
  return hom_negated(t,logic_contradiction(equality,refused,z));
}

static Theorem fullness_face_image(const FullnessPath *p,Symbol u,Theorem along){
  const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(along)->x,x=p->x,m=v->source,a=v->target,hx=hom_image(c,x),hu=hom_image(c,u),orbit=p->spec->face;
  Symbol face=term(orbit,m,x),body=c->mapper;
  Theorem display=set_image_membership(hu,face,body);
  Theorem chosen=fol_exists_intro(get_thm(display)->f,u,bool_implications_conjoin(along,exact(g,proof_symm(fol_value(u,body)))));
  Theorem has=fol_rewrite_reverse(chosen,display);
  Theorem image=apply(fact(s,"embedding-occurs-face-image",p->occ,x,g),bool_implications_conjoin(logic_weaken(g,v->occurs),logic_weaken(g,p->xIn)));
  Theorem moved=move_set(hu,has,image);
  return hom_same_face(&v->next,hx,hu,fol_align_conclusion(moved,set_in(hu,term(orbit,a,hx))));
}

static Theorem fullness_source_defective(const FullnessPath *p,Symbol first,Theorem firstFace,Theorem mateImage){
  const Fullness *f=p->spec;const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(firstFace)->x,b=context.Bvar0,x=p->x,y=p->y,m=v->source,E=p->edges.edge[0],ey=term(v->at,E,y);
  Symbol close=term(f->link,m,pair(y,first)),h=both(g,close),face=term(f->face,m,x);
  Theorem raw=fol_rewrite(logic_and_right(logic_assume(h)),opened(f->link,m,pair(y,first)));
  Theorem yLive=logic_and_left(raw),eyLive=occurrence_field_live(&v->old,0,y,yLive);
  Theorem common=chain(hom_same_face(&v->old,ey,first,logic_and_right(raw)),logic_eq_symmetry(logic_weaken(h,firstFace)));
  Theorem self=apply(fact(s,"orbit-self",v->old.space,ey,h),eyLive);
  Theorem on=move_set(ey,self,chain(exact(h,proof_symm(occurrence_face_view(&v->old,ey))),common));
  Theorem all=apply(fact(s,"map-ring-kernel-face-contained",p0(p->occ),x,h),logic_weaken(h,p->xIn));
  Theorem eyIn=occurrence_subset_member(face,v->kernel,ey,all,on);
  Theorem edgeGuard=bool_implications_conjoin(logic_weaken(h,v->occurs),bool_implications_conjoin(logic_weaken(h,p->minimal),bool_implications_conjoin(logic_weaken(h,p->yIn),eyIn)));
  Theorem hs=apply(fact(s,"embedding-occurs-kernel-edge-preserving",p->occ,y,h),edgeGuard);
  Theorem eq=logic_eq_symmetry(chain(hs,logic_weaken(h,mateImage)));
  Theorem inj=bool_implications_conjoin(logic_weaken(h,v->occurs),bool_implications_conjoin(logic_weaken(h,p->xIn),bool_implications_conjoin(on,eq)));
  Theorem point=apply(fact(s,"embedding-occurs-face-injective",p->occ,pair(x,ey),h),inj);
  Theorem move=fol_object_congruence(point,term(v->at,ctx_lift(E),b));
  Theorem wrong=chain(move,occurrence_edge_returns(&p->edges,0,y,yLive));
  Theorem deny=fol_align_conclusion(logic_weaken(h,p->denied),neg(get_thm(wrong)->y));
  return hom_negated(close,logic_contradiction(wrong,deny,boolean.False));
}

static Theorem fullness_injective_path(const FullnessPath *p,Theorem injective){
  const Fullness *f=p->spec;const OccurrenceHomRing *c=p->c;const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(injective)->x,b=context.Bvar0,z=boolean.False,m=v->source,a=v->target,x=p->x,y=p->y,hy=hom_image(c,y);
  Symbol norm=unary(f->norm,p->w),first=term(v->at,norm,z),rest=unary(f->tail,p->w),q=unary(f->norm,rest);
  Symbol root=pair(first,q),word=term(f->cons,first,q),R=term(f->link,ctx_lift(m),b);
  Theorem positive=fullness_positive(p,g);
  Theorem split=apply(kernel_path_list(s,"list-nonempty-decomposition",p->w,Y,g),positive);
  Theorem typed=kernel_path_list(s,"to-list-valid",rest,Y,g);
  Theorem asList=apply(kernel_path_list(s,"to-list-identity",p->w,Y,g),logic_weaken(g,p->typed));
  Theorem rooted=chain(chain(logic_eq_symmetry(asList),logic_and_right(split)),logic_eq_symmetry(kernel_path_list(s,"list-cons-normalized",first,rest,g)));
  Theorem tailPath=rewrite(logic_weaken(g,p->path),kernel_path_list(s,"list-path-cons",pair(p->ex,p->w),R,g));
  Theorem firstLink=hom_read_link(s,m,p->ex,first,apply(logic_and_right(tailPath),positive));
  Theorem steps=rewrite(logic_and_left(tailPath),fol_object_congruence(rooted,term(f->path,b,ctx_comp(R,ctx_keep(context.Tail)))));
  Theorem liveX=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,logic_weaken(g,p->xIn));
  Theorem twice=occurrence_edge_returns(&p->edges,0,x,liveX);
  Theorem start=fol_rewrite(firstLink,opened(f->link,m,pair(p->ex,first)));
  Theorem back=fol_object_congruence(twice,term(f->face,ctx_lift(m),b));
  Theorem along=move_set(first,logic_and_right(start),back);
  Theorem same=hom_same_face(&v->old,x,first,along);
  Theorem imageSame=fullness_face_image(p,first,along);
  Theorem change=fol_object_congruence(rooted,unary(f->range,unary(f->norm,b)));
  Theorem support=rewrite(logic_weaken(g,p->support),fol_object_congruence(change,set_subset(b,ctx_lift(v->kernel))));
  Theorem firstIn=logic_and_left(hom_cons_bounds(c,first,q,v->kernel,support));
  Theorem hxLive=fullness_image_liveness(p,x,logic_weaken(g,p->xIn));
  Theorem hyLive=fullness_image_liveness(p,y,logic_weaken(g,p->yIn));
  Theorem firstLive=fullness_image_liveness(p,first,firstIn);
  Theorem mate=fullness_ambient_mate(p,hxLive);
  Theorem targetFace=chain(fol_object_congruence(mate,term(f->face,ctx_lift(a),b)),imageSame);
  Theorem close=hom_along_link(c,1,hy,hom_image(c,first),hyLive,firstLive,targetFace);
  Theorem no=fullness_source_defective(p,first,same,mate);

  Theorem lastAt=fol_object_congruence(rooted,term(f->last,b,ctx_lift(p->ex)));
  Theorem rootLast=kernel_path_list(s,"list-last-or-cons",pair(first,q),p->ex,g);
  Theorem end=chain(logic_eq_symmetry(chain(lastAt,rootLast)),logic_weaken(g,p->end));
  Theorem sourceEnd=fol_object_congruence(logic_eq_symmetry(end),term(f->link,ctx_lift(m),pair(b,ctx_lift(first))));
  Theorem defective=rewrite(no,fol_object_congruence(sourceEnd,neg(b)));
  Theorem targetEnd=fol_object_congruence(logic_eq_symmetry(end),term(v->at,ctx_lift(v->graph),b));
  Theorem closes=rewrite(close,fol_object_congruence(targetEnd,term(f->link,ctx_lift(a),pair(b,ctx_lift(hom_image(c,first))))));
  Theorem mapEq=fol_object_congruence(rooted,term(f->map,b,ctx_comp(p->faceBody,ctx_keep(context.Tail))));
  Theorem composed=fact(s,"embedding-hom-face-labels",p1(p->occ),word,g);
  Theorem classes=chain(mapEq,logic_eq_symmetry(composed));
  Theorem unique=rewrite(injective,fol_object_congruence(classes,unary(f->inj,unary(f->norm,b))));
  Theorem simple=bool_implications_conjoin(typed,bool_implications_conjoin(support,bool_implications_conjoin(steps,bool_implications_conjoin(unique,closes))));
  Theorem base=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),simple));
  Theorem hom=apply(fact(s,"embedding-occurs-hom-ring-intro",p->occ,root,g),base);
  Theorem length=fol_object_congruence(rooted,unary(f->len,b));
  Theorem bound=rewrite(logic_weaken(g,p->small),logic_eq_argument(sets.In,length,f->six,false));
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),bool_implications_conjoin(hom,bound)));
  Theorem closed=apply(fact(s,"embedding-occurs-short-hom-ring-close",p->occ,root,g),data);
  return logic_contradiction(closed,fol_align_conclusion(defective,neg(get_thm(closed)->y)),z);
}

static Theorem fullness_transitive(const Fullness *f,Symbol g){
  DefinitionState *s=f->s;Symbol nat=require_natural(s),order=require_ordinal(s);
  Theorem natural=truth(g,four_color_ordinal_literal_natural(s,6));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(nat,f->six,f->six)));
  Theorem raw=fol_rewrite(ordinal,opened(order,f->six,f->six));
  return fol_rewrite(logic_and_left(raw),set_definition(sets.IsTransitiveSet,f->six,f->six));
}

static Theorem fullness_shorter(const FullnessPath *p,Symbol length,Theorem shorter){
  const Fullness *f=p->spec;Symbol g=get_thm(shorter)->x,n=unary(f->len,p->w);
  return set_theory_transitive_member(f->six,n,length,fullness_transitive(f,g),logic_weaken(g,p->small),shorter);
}

static Theorem fullness_rebuild_input(const FullnessPath *p,Theorem typed,Theorem small,Theorem support,Theorem path,Theorem end){
  const OccurrenceFaces *v=p->v;Symbol g=get_thm(typed)->x;
  Theorem rows=bool_implications_conjoin(typed,bool_implications_conjoin(small,bool_implications_conjoin(support,bool_implications_conjoin(path,end))));
  Theorem facts=bool_implications_conjoin(logic_weaken(g,p->yIn),bool_implications_conjoin(logic_weaken(g,p->image),rows));
  return bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),bool_implications_conjoin(logic_weaken(g,p->xIn),facts)));
}

static Theorem fullness_prune_path(const FullnessPath *p,Theorem exists,Theorem earlier,Theorem size){
  const Fullness *f=p->spec;Symbol g=get_thm(exists)->x,q=fol_witness(get_thm(exists)->y,true),n=unary(f->len,q);
  Theorem fields=fol_exists_eliminate(exists),rest=logic_and_right(fields),steps=logic_and_right(rest),last=logic_and_right(steps);
  Theorem shorter=logic_and_right(last),bound=fullness_shorter(p,n,shorter);
  Theorem step=rewrite(shorter,logic_eq_argument(sets.In,logic_weaken(g,size),n,true));
  Theorem prev=apply(fol_all_eliminate(logic_weaken(g,earlier),n),step);
  Theorem at=fol_all_eliminate(fol_align_conclusion(prev,fullness_claim(f,n)),pair(p->occ,pair(pair(p->x,p->y),q)));
  Theorem end=chain(logic_and_left(last),logic_weaken(g,p->end));
  Theorem next=fullness_rebuild_input(p,logic_and_left(fields),bound,logic_and_left(rest),logic_and_left(steps),end);
  Theorem guard=bool_implications_conjoin(next,logic_weaken(g,p->denied));
  return apply(at,bool_implications_conjoin(truth(g,eq_reflexive(n)),guard));
}

static Theorem fullness_prune_ring(const FullnessPath *p,Theorem exists){
  const Fullness *f=p->spec;const OccurrenceFaces *v=p->v;Symbol g=get_thm(exists)->x,root=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists),bad=logic_and_right(witness);
  Symbol length=unary(f->len,term(f->cons,p0(root),p1(root)));
  Theorem size=fullness_shorter(p,length,logic_and_right(bad));
  Theorem data=bool_implications_conjoin(logic_and_left(witness),size);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),data));
  Theorem closed=apply(fact(f->s,"embedding-occurs-short-hom-ring-close",p->occ,root,g),guard);
  return logic_contradiction(closed,fol_align_conclusion(logic_and_left(bad),neg(get_thm(closed)->y)),boolean.False);
}

static Theorem fullness_repeated_path(const FullnessPath *p,Theorem repeated,Theorem earlier,Theorem size){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;Symbol g=get_thm(repeated)->x;
  Theorem first=bool_implications_conjoin(logic_weaken(g,p->path),repeated);
  Theorem fields=bool_implications_conjoin(logic_weaken(g,p->typed),bool_implications_conjoin(logic_weaken(g,p->support),first));
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),fields));
  Theorem cases=apply(fact(s,"embedding-occurs-kernel-path-collision",p->occ,pair(p->ex,p->w),g),data);
  ThmBody row=view(get_thm(cases)->y,boolean.Or);
  Theorem shorter=fullness_prune_path(p,logic_and_right(logic_assume(both(g,row.x))),earlier,size);
  Theorem bad=fullness_prune_ring(p,logic_and_right(logic_assume(both(g,row.y))));
  return logic_or_cases(cases,shorter,bad);
}

static Theorem fullness_step(const Fullness *f,Symbol point,Theorem earlier,Theorem known){
  DefinitionState *s=f->s;Symbol g=get_thm(known)->x,occ=p0(point),points=p0(p1(point)),w=p1(p1(point));
  Symbol x=p0(points),y=p1(points),m=p0(p0(occ)),a=p0(p1(occ)),ex=term(f->at,unary(f->edge,m),x);
  Theorem size=logic_and_left(known),wrapped=logic_and_right(known),given=logic_and_left(wrapped),denied=logic_and_right(wrapped);
  Theorem ambient=logic_and_right(given),xData=logic_and_right(ambient),yData=logic_and_right(xData),edge=logic_and_right(yData);
  Theorem typed=logic_and_right(edge),small=logic_and_right(typed),support=logic_and_right(small),walk=logic_and_right(support);
  Theorem minimal=logic_and_left(ambient),xIn=logic_and_left(xData);
  OccurrenceFaces v=occurrence_faces_at(s,occ,x,logic_and_left(given),xIn,OCCURRENCE_PREEMBEDDING);
  OccurrenceHomRing c=occurrence_hom_ring(&v,ex,w);
  Symbol mapper=term(f->face,ctx_lift(a),c.mapper),labels=term(f->map,w,mapper);
  FullnessPath p={.spec=f,.v=&v,.c=&c,.occ=occ,.x=x,.y=y,.ex=ex,.w=w,.faceBody=mapper,
    .xIn=xIn,.yIn=logic_and_left(yData),.minimal=minimal,.image=logic_and_left(edge),.typed=logic_and_left(typed),
    .small=logic_and_left(small),.support=logic_and_left(support),.path=logic_and_left(walk),.end=logic_and_right(walk),
    .denied=denied,.edges=occurrence_central_edges_at(&v,occ,minimal)};
  Symbol test=unary(f->inj,unary(f->norm,labels)),yes=both(g,test),no=both(g,neg(test));
  Theorem choice=truth(g,boolean_tautology(term(boolean.Or,test,neg(test)),1,&test));
  Theorem simple=fullness_injective_path(&p,logic_and_right(logic_assume(yes)));
  Theorem repetition=fullness_repeated_path(&p,logic_and_right(logic_assume(no)),earlier,size);
  return logic_or_cases(choice,simple,repetition);
}

static Theorem fullness_induction(const Fullness *f){
  DefinitionState *s=f->s;Symbol g=boolean.True,predicate=fullness_claim(f,context.Bvar0);
  Theorem induction=hom_set_law(s,"nat-induction",predicate,predicate,g);
  ThmBody outer=view(get_thm(induction)->y,boolean.Impl);
  Symbol n=fol_witness(outer.x,false),claim=fullness_claim(f,n),point=fol_witness(claim,false);
  ThmBody index=view(get_thm(fol_evaluate(n,fol_body(outer.x,false)))->f,boolean.Impl);
  ThmBody step=view(index.y,boolean.Impl),row=view(get_thm(fol_evaluate(point,fol_body(claim,false)))->f,boolean.Impl);
  Symbol h=both(both(both(g,index.x),step.x),row.x);
  Theorem impossible=fullness_step(f,point,logic_extract(h,step.x),logic_and_right(logic_assume(h)));
  Theorem all=fol_all_intro(claim,logic_curry(fol_align_conclusion(impossible,row.y)));
  Theorem premise=fol_all_intro(outer.x,logic_curry(logic_curry(fol_align_conclusion(all,step.y))));
  return apply(induction,premise);
}

static Theorem occurrence_kernel_full_path(DefinitionState *s,ThmBody rule){
  Fullness f={.s=s,.occurs=require_map_configuration_occurs(s),.minimal=require_map_minimal_counterexample(s),
    .kernel=require_map_ring_kernel(s),.edge=require_map_edge(s),.face=require_map_face_orbit(s),
    .at=require_graph_apply(s),.typed=require_is_list(s),.len=require_list_length(s),.norm=require_to_list(s),
    .range=require_function_image(s),.cons=require_list_cons(s),.path=require_list_path(s),.link=require_map_rlink(s),
    .last=require_list_last_or(s),.map=require_list_map(s),.inj=require_injective_function(s),.tail=require_list_tail(s),
    .six=four_color_replacement_ordinal(s,6)};
  Symbol w=p1(Y),length=unary(f.len,w),g=both(rule.x,neg(rule.y));
  Theorem induction=fullness_induction(&f),natural=kernel_path_list(s,"list-length-natural",w,Y,g);
  Theorem previous=apply(fol_all_eliminate(truth(g,logic_close(induction)),length),natural);
  Theorem at=fol_all_eliminate(fol_align_conclusion(previous,fullness_claim(&f,length)),pair(X,Y));
  Theorem data=bool_implications_conjoin(truth(g,eq_reflexive(length)),logic_assume(g));
  Theorem impossible=apply(at,data),refuted=hom_negated(neg(rule.y),impossible);
  return fol_rewrite(refuted,boolean_equation(neg(neg(rule.y)),rule.y,1,&rule.y));
}

static Theorem occurrence_kernel_full_radius(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(p0(X)),r=p1(p0(X)),b=context.Bvar0;
  Symbol x=p0(Y),y=p1(Y),five=four_color_replacement_ordinal(s,5),six=four_color_replacement_ordinal(s,6);
  Theorem occur=logic_and_left(input),rest=logic_and_right(input),pts=logic_and_right(rest),more=logic_and_right(pts);
  Theorem xIn=logic_and_left(pts),yIn=logic_and_left(more),image=logic_and_right(more),minimal=logic_and_left(rest);
  Theorem patch=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),occur);
  Theorem cover=bool_implications_conjoin(patch,bool_implications_conjoin(xIn,yIn));
  Theorem path=apply(fact(s,"embedding-patch-kernel-radius-path",pair(m,r),pair(x,y),g),cover);
  Symbol w=fol_witness(get_thm(path)->y,true),ns=require_natural_successor(s),z=boolean.False;
  Theorem pieces=fol_exists_eliminate(path),fields=logic_and_right(pieces),support=logic_and_right(fields);
  Theorem raw=logic_and_left(fields);
  Symbol n5=z;for(unsigned i=0;i<5;++i)n5=unary(ns,n5);
  Theorem exactFive=truth(g,eq_reflexive(z));
  for(unsigned i=0;i<5;++i){
    Theorem move=fol_object_congruence(exactFive,unary(ns,b));
    exactFive=chain(move,exact(g,four_color_ordinal_literal_next(s,i)));
  }
  exactFive=fol_align_conclusion(exactFive,eq_value(n5,five));
  Theorem size=chain(raw,exactFive),below=truth(g,four_color_ordinal_literal_member(s,5,6));
  Theorem small=rewrite(fol_align_conclusion(below,set_in(five,six)),logic_eq_argument(sets.In,logic_eq_symmetry(size),six,false));
  Theorem actual=bool_implications_conjoin(logic_and_left(pieces),bool_implications_conjoin(small,support));
  Theorem data=bool_implications_conjoin(occur,bool_implications_conjoin(minimal,bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,bool_implications_conjoin(image,actual)))));
  return apply(fact(s,"embedding-occurs-kernel-full-path",X,pair(Y,w),g),data);
}
