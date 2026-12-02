typedef struct {
  const OccurrenceFaces *v;
  Symbol x,y,z,w,range,body,face;
  Theorem minimal,xIn,yIn,image,nonempty,path,cover,onX,yLive;
  CentralEdge edges;
} KernelInjection;

static Theorem kernel_injection_entry(const KernelInjection *p,Symbol i,Theorem bound){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,normal=unary(require_to_list(s),p->w),x=term(v->at,normal,i);
  Theorem norm=kernel_path_list(s,"list-length-normalized",p->w,Y,g);
  Theorem index=move_set(i,bound,logic_eq_symmetry(norm));
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem on=list_index_range(s,normal,i,kernel_path_list(s,"to-list-valid",p->w,Y,g),index);
  fol_fold_end(&raw);
  Symbol central=term(require_map_edge_central(s),pair(v->source,v->target),v->graph),area=set_intersect2(v->kernel,central);
  Theorem support=occurrence_subset_member(p->range,area,x,p->cover,on);
  return logic_and_left(fol_rewrite(support,set_intersection_membership(x,v->kernel,central)));
}

static Theorem kernel_injection_cancel(const KernelInjection *p,Theorem faces){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(faces)->x,x=p->x,y=p->y;
  Theorem own=apply(fact(s,"orbit-self",v->old.space,y,g),logic_weaken(g,p->yLive));
  Theorem named=chain(exact(g,proof_symm(occurrence_face_view(&v->old,y))),logic_eq_symmetry(faces));
  Theorem on=move_set(y,own,named);
  Theorem points=bool_implications_conjoin(logic_weaken(g,p->xIn),bool_implications_conjoin(on,logic_weaken(g,p->image)));
  return apply(fact(s,"embedding-occurs-face-injective",X,pair(x,y),g),bool_implications_conjoin(logic_weaken(g,v->occurs),points));
}

static Theorem kernel_injection_lift(const KernelInjection *p,Theorem different){
  const OccurrenceFaces *v=p->v;DefinitionState *s=v->s;
  Symbol g=get_thm(different)->x,b=context.Bvar0,zero=boolean.False,z=p->z,x=p->x,y=p->y,m=v->source,a=v->target;
  Symbol at=v->at,F=p->face,E=p->edges.edge[0],E1=p->edges.edge[1],normal=unary(require_to_list(s),p->w),j=unary(require_successor(s),zero);
  Symbol next=term(at,normal,j),ez=term(at,E,z),h=v->graph,hx=term(at,h,x);
  (void)term(at,h,y);
  Symbol hz=term(at,h,z),hez=term(at,h,ez);
  Theorem successor=hom_empty_list_rule(s,"list-path-value-successor",pair(p->w,zero),p->body,g);
  Theorem fields=bool_implications_conjoin(logic_weaken(g,p->path),bool_implications_conjoin(logic_weaken(g,p->nonempty),different));
  Theorem row=apply(successor,fields);
  Theorem step=hom_read_link(s,m,z,next,logic_and_right(row));
  Theorem zIn=kernel_injection_entry(p,zero,logic_weaken(g,p->nonempty)),nextIn=kernel_injection_entry(p,j,logic_and_left(row));
  Theorem data=bool_implications_conjoin(zIn,bool_implications_conjoin(nextIn,step));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),data));
  Theorem mate=logic_and_left(apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(z,next),g),guard));

  Symbol face=term(F,m,x),mapper=term(at,ctx_lift(h),b);
  Theorem display=set_image_membership(hz,face,mapper);
  Theorem chosen=fol_exists_intro(get_thm(display)->f,z,bool_implications_conjoin(logic_weaken(g,p->onX),exact(g,proof_symm(fol_value(z,mapper)))));
  Theorem present=fol_rewrite_reverse(chosen,display);
  Theorem orbit=apply(fact(s,"embedding-occurs-face-image",X,x,g),bool_implications_conjoin(logic_weaken(g,v->occurs),logic_weaken(g,p->xIn)));
  Theorem on=move_set(hz,present,orbit);
  Theorem toY=fol_object_congruence(logic_weaken(g,p->image),term(F,ctx_lift(a),b));
  Theorem atY=move_set(hz,fol_align_conclusion(on,set_in(hz,term(F,a,hx))),toY);
  Theorem lift=apply(fact(s,"embedding-occurs-lift-face-dart",X,pair(y,hz),g),
    bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->yIn),atY)));
  Symbol t=fol_witness(get_thm(lift)->y,true);
  Theorem found=fol_exists_eliminate(lift),part=logic_and_right(found),tIn=logic_and_left(part),tImage=logic_and_right(part);
  Theorem value=occurrence_kernel_image_edge(v,z,logic_weaken(g,p->minimal),zIn,mate);
  Theorem hMate=chain(fol_object_congruence(tImage,term(at,ctx_lift(E1),b)),logic_eq_symmetry(value));
  hMate=fol_align_conclusion(hMate,eq_value(term(at,E1,term(at,h,t)),hez));
  Theorem points=bool_implications_conjoin(tIn,bool_implications_conjoin(mate,hMate));
  Theorem inputs=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),points));
  Theorem exactMate=apply(fact(s,"embedding-occurs-kernel-full",X,pair(t,ez),g),inputs);
  Theorem tLive=occurrence_subset_member(v->kernel,v->old.darts,t,v->kernelSubset,tIn);
  Theorem zLive=occurrence_subset_member(v->kernel,v->old.darts,z,v->kernelSubset,zIn);
  Theorem tBack=occurrence_edge_returns(&p->edges,0,t,tLive),zBack=occurrence_edge_returns(&p->edges,0,z,zLive);
  Theorem equal=chain(chain(logic_eq_symmetry(tBack),fol_object_congruence(exactMate,term(at,ctx_lift(E),b))),zBack);
  Theorem imageFace=hom_same_face(&v->old,y,t,logic_and_left(found));
  Theorem toZ=chain(imageFace,fol_object_congruence(equal,term(F,ctx_lift(m),b)));
  Theorem common=chain(hom_same_face(&v->old,x,z,logic_weaken(g,p->onX)),logic_eq_symmetry(toZ));
  return kernel_injection_cancel(p,common);
}

static Theorem occurrence_kernel_injective(const OccurrenceFaces *v,Symbol y,Theorem minimal,Theorem yIn,Theorem image){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=v->anchor,m=v->source,zero=boolean.False;
  Symbol E=unary(require_map_edge(s),m),ex=term(v->at,E,x),F=require_map_face_orbit(s);
  CentralEdge edges=occurrence_central_edges(v,minimal);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem yLive=occurrence_subset_member(v->kernel,v->old.darts,y,v->kernelSubset,yIn);
  Theorem exLive=occurrence_field_live(&v->old,0,x,xLive),twice=occurrence_edge_returns(&edges,0,x,xLive);
  Theorem eexIn=rewrite(v->anchorIn,logic_eq_argument(sets.In,logic_eq_symmetry(twice),v->kernel,false));
  Theorem data=bool_implications_conjoin(exLive,bool_implications_conjoin(eexIn,yIn));
  Theorem walk=apply(fact(s,"embedding-occurs-central-walk",X,pair(ex,y),g),bool_implications_conjoin(v->occurs,data));
  Symbol word=fol_witness(get_thm(walk)->y,true),n=unary(require_list_length(s),word),last=term(require_list_last_or(s),word,zero);
  Symbol normal=unary(require_to_list(s),word),z=term(v->at,normal,zero),R=require_map_rlink(s),body=term(R,ctx_lift(m),b);
  Theorem found=fol_exists_eliminate(walk),non=logic_and_right(found),links=logic_and_right(non),tails=logic_and_right(links);
  Theorem linear=rewrite(logic_and_left(links),fact(s,"map-rlink-path-linear",m,pair(ex,word),g));
  Theorem shape=apply(kernel_path_list(s,"to-list-identity",word,Y,g),logic_and_left(found));
  Theorem whole=fol_object_congruence(shape,term(require_list_cons(s),ctx_lift(ex),b));
  Theorem steps=rewrite(logic_and_right(linear),fol_object_congruence(whole,term(require_list_path(s),b,ctx_comp(body,ctx_keep(context.Tail)))));
  Theorem split=rewrite(steps,kernel_path_list(s,"list-path-cons",pair(ex,word),body,g));
  Theorem positive=set_member_nonempty(n,zero,logic_and_left(non));
  Theorem first=hom_read_link(s,m,ex,z,apply(logic_and_right(split),positive));
  Theorem raw=fol_rewrite(first,opened(R,m,pair(ex,z)));
  Theorem on=move_set(z,logic_and_right(raw),fol_object_congruence(twice,term(F,ctx_lift(m),b)));
  KernelInjection k={.v=v,.x=x,.y=y,.z=z,.w=word,.range=unary(require_function_image(s),normal),.body=body,.face=F,
    .minimal=minimal,.xIn=v->anchorIn,.yIn=yIn,.image=image,.nonempty=logic_and_left(non),.path=logic_and_left(split),
    .cover=logic_and_left(tails),.onX=on,.yLive=yLive,.edges=edges};
  Symbol test=eq_value(z,last),h=both(g,test),j=both(g,neg(test));
  Theorem cases=truth(g,boolean_tautology(term(boolean.Or,test,neg(test)),1,&test));
  Theorem same=hom_same_face(&v->old,x,z,logic_weaken(h,on));
  Theorem print=fol_object_congruence(logic_and_right(logic_assume(h)),term(F,ctx_lift(m),b));
  Theorem equal=chain(chain(same,print),logic_weaken(h,logic_and_right(tails)));
  Theorem firstCase=kernel_injection_cancel(&k,equal),moreCase=kernel_injection_lift(&k,logic_and_right(logic_assume(j)));
  Symbol goal=eq_value(x,y);
  return logic_or_cases(cases,fol_align_conclusion(firstCase,goal),fol_align_conclusion(moreCase,goal));
}
