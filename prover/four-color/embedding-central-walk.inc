static Symbol occurrence_central_set(const OccurrenceFaces *v){
  return term(require_map_edge_central(v->s),pair(v->source,v->target),v->graph);
}

static Theorem occurrence_closure_member(const OccurrenceFaces *v,Symbol set,Symbol x){
  Theorem openedClosure=opened(require_map_face_closure(v->s),v->source,set);
  ThmBody operands=view(get_thm(openedClosure)->f,sets.Iunion);
  Theorem change=proof_congruence(sets.In,proof_refl(x),openedClosure);
  return proof_trans(change,set_iunion_membership(x,operands.x,operands.y));
}

static Theorem occurrence_central_cover(const OccurrenceFaces *v,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=v->g,x=v->anchor,set=occurrence_central_set(v),ring=p1(p0(X));
  Symbol region=term(require_map_region(s),v->source,v->kernel),zone=term(require_map_face_closure(s),v->source,set);
  Theorem includes=apply(fact(s,"embedding-pre-cover",v->pre,v->graph,g),v->preProof);
  Theorem subset=fol_rewrite(includes,opened(require_map_preembedding_cover(s),v->pre,v->graph));
  Theorem belongs=occurrence_region_member(v,x,v->anchorIn);
  Theorem inside=occurrence_subset_member(region,zone,x,subset,belongs);
  Theorem cover=fol_rewrite(inside,occurrence_closure_member(v,set,x));
  Symbol z=fol_witness(get_thm(cover)->y,true);
  Theorem witness=fol_exists_eliminate(cover),member=logic_and_left(witness);
  Theorem align=proof_congruence(sets.In,proof_refl(x),occurrence_face_view(&v->old,z));
  Theorem raw=fol_rewrite(logic_and_right(witness),align);
  Theorem same=occurrence_face_equal(&v->old,z,x,raw);
  OccurrenceNodes n={.faces=v,.ring=ring};
  Theorem exposed=fol_rewrite(member,occurrence_central_member(&n,z));
  Theorem zKernel=occurrence_kernel_transport(&n,x,z,v->anchorIn,logic_and_left(exposed),logic_eq_symmetry(same));
  Theorem named=chain(chain(exact(g,occurrence_face_view(&v->old,z)),same),exact(g,proof_symm(occurrence_face_view(&v->old,x))));
  Theorem result=bool_implications_conjoin(zKernel,bool_implications_conjoin(member,named));
  return fol_exists_intro(goal,z,result);
}

typedef struct {
  const OccurrenceFaces *occurrence;
  Symbol central,kernelRegion,allowed,allowedRegion,centralKernel,edge;
  Theorem valid,plain;
} CentralWalk;

typedef struct {
  Symbol dart;
  Theorem live,on,face;
} CentralCover;

static CentralCover occurrence_central_representative(const CentralWalk *c,Symbol p,Theorem kernel){
  const OccurrenceFaces *v=c->occurrence;DefinitionState *s=v->s;
  Symbol g=get_thm(kernel)->x;
  Theorem exists=apply(fact(s,"embedding-occurs-central-cover",X,p,g),bool_implications_conjoin(logic_weaken(g,v->occurs),kernel));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem found=fol_exists_eliminate(exists),in=logic_and_left(found),tail=logic_and_right(found);
  Theorem region=occurrence_region_member(v,z,in);
  Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(region,logic_and_left(tail)),
    set_intersection_membership(z,c->kernelRegion,c->central));
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,z,v->kernelSubset,in);
  Theorem set=opened(require_map_region(s),v->source,c->allowed);
  Theorem typed=fol_rewrite_reverse(bool_implications_conjoin(live,meet),occurrence_select_member(s,set,z));
  return (CentralCover){.dart=z,.live=live,.on=typed,.face=logic_and_right(tail)};
}

static Theorem occurrence_central_walk_member(const CentralWalk *c,Symbol x,Theorem region){
  const OccurrenceFaces *v=c->occurrence;DefinitionState *s=v->s;
  Theorem expanded=opened(require_map_region(s),v->source,c->allowed);
  Theorem parts=fol_rewrite(region,occurrence_select_member(s,expanded,x));
  Theorem fields=fol_rewrite(logic_and_right(parts),set_intersection_membership(x,c->kernelRegion,c->central));
  Theorem kernel=opened(require_map_region(s),v->source,v->kernel);
  Theorem hit=fol_rewrite(logic_and_left(fields),occurrence_select_member(s,kernel,x));
  Theorem both=bool_implications_conjoin(logic_and_right(hit),logic_and_right(fields));
  return fol_rewrite_reverse(both,set_intersection_membership(x,v->kernel,c->central));
}

static Theorem occurrence_central_walk_range(const CentralWalk *c,Symbol first,Symbol last,Theorem before,Theorem terminal,Theorem typed){
  const OccurrenceFaces *v=c->occurrence;DefinitionState *s=v->s;
  Symbol g=get_thm(typed)->x,b=context.Bvar0,word=term(require_list_snoc(s),first,last),norm=require_to_list(s);
  Symbol range=require_function_image(s),image=unary(range,unary(norm,word));
  Theorem normalized=apply(truth(g,list_truth(s,"to-list-identity",word,Y)),typed);
  Theorem output=chain(fol_object_congruence(normalized,unary(range,b)),truth(g,list_truth(s,"list-snoc-image",first,last)));
  ThmBody sides=view(view(get_thm(output)->y,equality_axioms.Eq).y,sets.Union2);
  Symbol x=set_subset_witness(image,c->centralKernel),h=both(g,set_in(x,image));
  Theorem member=move_set(x,logic_and_right(logic_assume(h)),logic_weaken(h,output));
  Theorem cases=fol_rewrite(member,set_union2_membership(x,sides.x,sides.y));
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol in=both(h,options.x),point=both(h,options.y);
  Theorem earlier=occurrence_subset_member(sides.x,c->allowedRegion,x,before,logic_and_right(logic_assume(in)));
  Theorem a=occurrence_central_walk_member(c,x,earlier);
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(point)),set_singleton_membership(x,last));
  Theorem end=occurrence_central_walk_member(c,last,logic_weaken(point,terminal));
  Theorem bNew=rewrite(end,logic_eq_argument(sets.In,logic_eq_symmetry(equal),c->centralKernel,false));
  Theorem result=logic_or_cases(cases,a,bNew);
  return set_subset_intro(image,c->centralKernel,logic_curry(fol_align_conclusion(result,set_in(x,c->centralKernel))));
}

static Theorem occurrence_walk_retarget(const CentralWalk *c,Symbol start,Symbol x,Symbol word,
                                        Theorem xLive,Theorem path,CentralCover z){
  const OccurrenceFaces *v=c->occurrence;DefinitionState *s=v->s;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0;
  Theorem geom=bool_implications_conjoin(c->valid,c->plain);
  Theorem adjust=apply(fact(s,"map-node-face-edge",v->source,z.dart,g),bool_implications_conjoin(geom,z.live));
  Theorem after=fol_object_congruence(adjust,term(v->at,ctx_lift(c->edge),b));
  Theorem plain=fol_rewrite(c->plain,opened(require_map_plain(s),v->source,v->source));
  Theorem returns=logic_and_left(apply(fol_all_eliminate(plain,z.dart),z.live));
  Theorem back=chain(after,returns);
  Theorem face=chain(fol_object_congruence(back,term(require_map_face_orbit(s),ctx_lift(v->source),b)),z.face);
  Symbol args=pair(v->source,pair(start,x));
  Theorem input=bool_implications_conjoin(xLive,bool_implications_conjoin(path,face));
  return apply(fact(s,"map-rlink-path-retarget-start",args,word,g),input);
}

static Theorem occurrence_central_walk(const OccurrenceFaces *v,Symbol x,Symbol y,Theorem startLive,Theorem yIn,Symbol goal){
  DefinitionState *s=v->s;Symbol g=v->g,m=v->source,b=context.Bvar0,ring=p1(p0(X));
  Symbol region=require_map_region(s),central=occurrence_central_set(v),KRegion=term(region,m,v->kernel);
  Symbol allowed=set_intersect2(KRegion,central),ARegion=term(region,m,allowed);
  Theorem embed=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,ring,g),embed);
  Theorem shape=apply(fact(s,"embedding-patch-geometry",m,ring,g),embed);
  Theorem geo=fol_rewrite(shape,opened(require_map_patch_geometry(s),m,ring));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geo)));
  CentralWalk c={.occurrence=v,.central=central,.kernelRegion=KRegion,.allowed=allowed,.allowedRegion=ARegion,
    .centralKernel=set_intersect2(v->kernel,central),.edge=unary(require_map_edge(s),m),.valid=valid,.plain=plain};
  Symbol ex=term(v->at,c.edge,x);
  CentralCover a=occurrence_central_representative(&c,ex,v->anchorIn);
  CentralCover z=occurrence_central_representative(&c,y,yIn);
  Theorem pre=apply(fact(s,"embedding-pre-connected",v->pre,v->graph,g),v->preProof);
  Theorem set=fol_rewrite(pre,opened(require_map_preembedding_connected(s),v->pre,v->graph));
  Theorem connected=fol_rewrite(set,opened(require_map_rlink_connected(s),m,allowed));
  Theorem exists=apply(fol_all_eliminate(connected,pair(a.dart,z.dart)),bool_implications_conjoin(a.on,z.on));
  Symbol p=fol_witness(get_thm(exists)->y,true),snoc=require_list_snoc(s),tail=term(snoc,p,z.dart);
  Theorem data=fol_exists_eliminate(exists);
  Symbol fz=term(v->at,v->old.face,a.dart),start=term(v->at,unary(require_map_node(s),m),fz);
  Theorem old=logic_and_right(data);
  Theorem path=occurrence_walk_retarget(&c,start,x,tail,startLive,old,a);
  Theorem typed=truth(g,list_truth(s,"list-snoc-valid",p,z.dart));
  Theorem neighbors=occurrence_central_walk_range(&c,p,z.dart,logic_and_left(data),z.on,typed);
  Symbol len=require_list_length(s),n=unary(len,p),ordinal=unary(require_natural_successor(s),n);
  Theorem size=truth(g,list_truth(s,"list-snoc-length",p,z.dart));
  Theorem known=truth(g,proof_symm(four_color_zero_successor_member(s,n)));
  known=fol_align_conclusion(known,set_in(boolean.False,ordinal));
  Theorem nonempty=move_set(boolean.False,known,logic_eq_symmetry(size));
  Theorem last=truth(g,list_truth(s,"list-last-or-snoc",pair(p,z.dart),boolean.False));
  Theorem face=chain(fol_object_congruence(last,term(require_map_face_orbit(s),ctx_lift(m),b)),z.face);
  Theorem facts=bool_implications_conjoin(path,bool_implications_conjoin(neighbors,face));
  Theorem result=bool_implications_conjoin(typed,bool_implications_conjoin(nonempty,facts));
  return fol_exists_intro(goal,tail,result);
}
