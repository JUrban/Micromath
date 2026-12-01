typedef struct {
  const EmbeddingPerimeter *p;
  Symbol kernel,region,faceOrbit,faceSpace,step,link,last,snoc,normal,image;
  Theorem subset,closed;
} RadiusPath;

typedef struct {
  Symbol centerDart,endpointDart,centerMate,endpointMate;
  Theorem centerIn,endpointIn,centerMateIn,endpointMateIn,centerFace,endpointFace,mateFaces;
} RadiusPair;

static Theorem perimeter_list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,list_truth(s,name,x,y));
}

static Theorem radius_subset_member(Symbol from,Symbol to,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,from,to)),logic_weaken(g,subset)),member);
}

static Symbol radius_face(const RadiusPath *v,Symbol x){return term(v->faceOrbit,v->p->m,x);}
static Symbol radius_mate(const RadiusPath *v,Symbol x){return term(v->p->at,v->p->edge,x);}
static Symbol radius_range(const RadiusPath *v,Symbol w){return unary(v->image,unary(v->normal,w));}

static Theorem radius_region_read(const RadiusPath *v,Symbol base,Symbol x){
  DefinitionState *s=v->p->s;
  return perimeter_selection_member(s,opened(require_map_region(s),v->p->m,base),x);
}

static Theorem radius_carrier(const RadiusPath *v,Symbol x,Theorem point){
  return radius_subset_member(v->kernel,v->p->darts,x,v->subset,point);
}

static Theorem radius_named_face(const RadiusPath *v,Symbol x,Symbol g){
  Symbol raw=term(v->p->orbit,v->faceSpace,x);
  return fol_align_conclusion(exact(g,opened(v->faceOrbit,v->p->m,x)),eq_value(radius_face(v,x),raw));
}

static Theorem radius_same_face(const RadiusPath *v,Symbol x,Symbol y,Theorem in){
  const EmbeddingPerimeter *p=v->p;
  Symbol g=get_thm(in)->x;
  Theorem source=radius_named_face(v,x,g),dest=radius_named_face(v,y,g);
  Theorem raw=rewrite(in,logic_eq_argument(sets.In,source,y,true));
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->facePerm),raw));
  Theorem same=apply(fact(p->s,"orbit-equal",v->faceSpace,pair(x,y),g),input);
  return chain(chain(source,same),logic_eq_symmetry(dest));
}

static Theorem radius_in_kernel_face(const RadiusPath *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn){
  const EmbeddingPerimeter *p=v->p;DefinitionState *s=p->s;
  Symbol g=get_thm(yIn)->x,b=context.Bvar0;
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->subset),bool_implications_conjoin(logic_weaken(g,xIn),logic_weaken(g,v->closed)));
  Theorem cover=apply(fact(s,"orbit-least",v->faceSpace,pair(x,v->kernel),g),input);
  Theorem f=radius_named_face(v,x,g);
  Theorem named=rewrite(cover,fol_object_congruence(logic_eq_symmetry(f),set_subset(b,ctx_lift(v->kernel))));
  return radius_subset_member(radius_face(v,x),v->kernel,y,named,yIn);
}

static RadiusPair radius_choose_pair(const RadiusPath *v,Symbol center,Symbol end,Theorem cIn,Theorem eIn,Theorem atRadius){
  DefinitionState *s=v->p->s;
  Symbol m=v->p->m,adj=require_map_face_adjacent(s);
  Theorem data=fol_rewrite(atRadius,opened(require_at_radius_two(s),pair(m,v->region),pair(center,end)));
  Symbol q=fol_witness(get_thm(data)->y,true);
  Theorem evidence=fol_exists_eliminate(data),adjacent=logic_and_right(evidence);
  Theorem qRegion=logic_and_right(fol_rewrite(logic_and_left(evidence),radius_region_read(v,v->region,q)));
  Theorem qIn=logic_and_right(fol_rewrite(qRegion,radius_region_read(v,v->kernel,q)));
  Theorem first=fol_rewrite(logic_and_left(adjacent),opened(adj,m,pair(center,q)));
  Theorem second=fol_rewrite(logic_and_right(adjacent),opened(adj,m,pair(end,q)));
  Symbol a=fol_witness(get_thm(first)->y,true),b=fol_witness(get_thm(second)->y,true),ea=radius_mate(v,a),eb=radius_mate(v,b);
  Theorem one=fol_exists_eliminate(first),two=fol_exists_eliminate(second);
  Theorem ac=logic_and_left(one),be=logic_and_left(two),eaQ=logic_and_right(one),ebQ=logic_and_right(two);
  Theorem aToQ=radius_same_face(v,q,ea,eaQ),bToQ=radius_same_face(v,q,eb,ebQ);
  return (RadiusPair){.centerDart=a,.endpointDart=b,.centerMate=ea,.endpointMate=eb,
    .centerIn=radius_in_kernel_face(v,center,a,cIn,ac),.endpointIn=radius_in_kernel_face(v,end,b,eIn,be),
    .centerMateIn=radius_in_kernel_face(v,q,ea,qIn,eaQ),.endpointMateIn=radius_in_kernel_face(v,q,eb,qIn,ebQ),
    .centerFace=radius_same_face(v,center,a,ac),.endpointFace=radius_same_face(v,end,b,be),
    .mateFaces=chain(logic_eq_symmetry(aToQ),bToQ)};
}

static Theorem radius_back_face(const RadiusPath *v,Symbol x,Theorem live){
  const EmbeddingPerimeter *p=v->p;
  Symbol g=get_thm(live)->x,b=context.Bvar0;
  Theorem rows=fol_rewrite(logic_weaken(g,p->plain),opened(require_map_plain(p->s),p->m,p->m));
  Theorem back=logic_and_left(apply(fol_all_eliminate(rows,x),live));
  return fol_object_congruence(back,term(v->faceOrbit,ctx_lift(p->m),b));
}

static Theorem radius_link(const RadiusPath *v,Symbol a,Symbol b,Theorem aLive,Theorem bLive,Theorem same){
  Symbol g=get_thm(aLive)->x;
  Theorem data=bool_implications_conjoin(aLive,bool_implications_conjoin(bLive,same));
  return apply(fact(v->p->s,"map-rlink-ring-from-face-match",v->p->m,pair(a,b),g),data);
}

static Theorem radius_list_append(const RadiusPath *v,Symbol tail,Symbol dart,Theorem cover,Theorem member,Theorem typed){
  DefinitionState *s=v->p->s;
  Symbol g=get_thm(cover)->x,b=context.Bvar0,one=set_singleton(dart),old=radius_range(v,tail),q=term(v->snoc,tail,dart);
  Theorem last=apply(truth(g,set_singleton_subset_member(dart,v->kernel)),member);
  Theorem unioned=apply(truth(g,set_union_subset(old,one,v->kernel)),bool_implications_conjoin(cover,last));
  Theorem norm=apply(perimeter_list(s,"to-list-identity",q,Y,g),typed);
  Theorem displayed=chain(fol_object_congruence(norm,unary(v->image,b)),perimeter_list(s,"list-snoc-image",tail,dart,g));
  return rewrite(unioned,fol_object_congruence(logic_eq_symmetry(displayed),set_subset(b,ctx_lift(v->kernel))));
}

static Theorem radius_package_walk(const RadiusPath *v,Symbol goal,Symbol start,const Symbol darts[5],
    const Theorem points[5],const Theorem links[5]){
  DefinitionState *s=v->p->s;
  Symbol g=get_thm(links[0])->x,z=boolean.False,b=context.Bvar0,m=v->p->m,tail=z,succ=require_natural_successor(s);
  Theorem path=four_color_single_list_path(s,v->step,start,g);
  Theorem last=perimeter_list(s,"list-last-or-empty",start,Y,g),length=perimeter_list(s,"list-length-empty",X,Y,g);
  Theorem cover=rewrite(truth(g,set_empty_subset(v->kernel)),fol_object_congruence(logic_eq_symmetry(four_color_empty_list_image(s,g)),
    set_subset(b,ctx_lift(v->kernel))));
  Theorem typed=0;
  for(unsigned i=0;i<5;++i){
    Symbol point=darts[i],next=term(v->snoc,tail,point);
    Theorem atLast=fol_object_congruence(logic_eq_symmetry(last),term(v->link,ctx_lift(m),pair(b,ctx_lift(point))));
    Theorem across=rewrite(links[i],atLast);
    Theorem data=bool_implications_conjoin(path,across);
    path=apply(fact(s,"map-rlink-list-path-snoc",pair(m,start),pair(tail,point),g),data);
    typed=perimeter_list(s,"list-snoc-valid",tail,point,g);
    cover=radius_list_append(v,tail,point,cover,points[i],typed);
    Theorem nextLength=perimeter_list(s,"list-snoc-length",tail,point,g);
    length=chain(nextLength,fol_object_congruence(length,unary(succ,b)));
    last=perimeter_list(s,"list-last-or-snoc",pair(tail,point),start,g);
    tail=next;
  }
  Theorem data=bool_implications_conjoin(typed,bool_implications_conjoin(length,bool_implications_conjoin(cover,
    bool_implications_conjoin(path,last))));
  return fol_exists_intro(goal,tail,data);
}

static Theorem radius_kernel_path(const EmbeddingPerimeter *p,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Symbol goal){
  DefinitionState *s=p->s;
  Symbol g=get_thm(xIn)->x,m=p->m,b=context.Bvar0,rlink=require_map_rlink(s);
  Symbol kernel=term(require_map_ring_kernel(s),m,p->r);
  Theorem k=fact(s,"map-ring-kernel-face-closed",m,p->r,g);
  RadiusPath v={.p=p,.kernel=kernel,.region=term(require_map_region(s),m,kernel),
    .faceOrbit=require_map_face_orbit(s),.faceSpace=pair(p->darts,p->face),
    .step=term(rlink,ctx_lift(m),b),.link=rlink,.last=require_list_last_or(s),.snoc=require_list_snoc(s),
    .normal=require_to_list(s),.image=require_function_image(s),.subset=logic_and_left(k),.closed=logic_and_right(k)};
  Theorem shape=fol_rewrite(p->patch,opened(require_map_embeddable(s),m,p->r));
  Theorem radius=logic_and_right(logic_and_right(shape));
  Theorem exists=fol_rewrite(radius,opened(require_map_radius_two(s),m,kernel));
  Symbol center=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists),regionCenter=logic_and_left(witness),rows=logic_and_right(witness);
  Theorem inCenter=logic_and_right(fol_rewrite(regionCenter,radius_region_read(&v,kernel,center)));
  Theorem regionX=fol_rewrite_reverse(bool_implications_conjoin(radius_carrier(&v,x,xIn),xIn),radius_region_read(&v,kernel,x));
  Theorem regionY=fol_rewrite_reverse(bool_implications_conjoin(radius_carrier(&v,y,yIn),yIn),radius_region_read(&v,kernel,y));
  Theorem toX=apply(fol_all_eliminate(rows,x),regionX),toY=apply(fol_all_eliminate(rows,y),regionY);
  RadiusPair l=radius_choose_pair(&v,center,x,inCenter,xIn,toX),r=radius_choose_pair(&v,center,y,inCenter,yIn,toY);
  Symbol a=l.centerDart,c=l.endpointDart,d=r.centerDart,f=r.endpointDart;
  Symbol start=radius_mate(&v,x),ea=l.centerMate,ef=r.endpointMate;
  Theorem xLive=radius_carrier(&v,x,xIn),aLive=radius_carrier(&v,a,l.centerIn),cLive=radius_carrier(&v,c,l.endpointIn);
  Theorem eaLive=radius_carrier(&v,ea,l.centerMateIn),dLive=radius_carrier(&v,d,r.centerIn);
  Theorem efLive=radius_carrier(&v,ef,r.endpointMateIn),fLive=radius_carrier(&v,f,r.endpointIn),yLive=radius_carrier(&v,y,yIn);
  Theorem carrier=fol_rewrite(fact(s,"map-closed-carrier",m,Y,g),opened(require_map_closed(s),m,p->darts));
  Theorem startLive=perimeter_closed_value(p,p->darts,p->edge,x,logic_and_left(carrier),xLive);
  Theorem edges[5];
  edges[0]=radius_link(&v,start,c,startLive,cLive,chain(radius_back_face(&v,x,xLive),l.endpointFace));
  edges[1]=radius_link(&v,c,ea,cLive,eaLive,logic_eq_symmetry(l.mateFaces));
  Theorem centers=chain(logic_eq_symmetry(l.centerFace),r.centerFace);
  edges[2]=radius_link(&v,ea,d,eaLive,dLive,chain(radius_back_face(&v,a,aLive),centers));
  edges[3]=radius_link(&v,d,ef,dLive,efLive,r.mateFaces);
  edges[4]=radius_link(&v,ef,y,efLive,yLive,chain(radius_back_face(&v,f,fLive),logic_eq_symmetry(r.endpointFace)));
  Symbol tail[]={c,ea,d,ef,y};
  Theorem points[]={l.endpointIn,l.centerMateIn,r.centerIn,r.endpointMateIn,yIn};
  return radius_package_walk(&v,goal,start,tail,points,edges);
}
