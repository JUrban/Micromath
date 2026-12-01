typedef struct {
  const SpokeBoundary *v;
  Symbol op,area,region,strict,band,rim,inverse,data;
  Theorem minimal,bridge,plain;
} SpokeDisk;

static Symbol spoke_node(const SpokeBoundary *v,Symbol x){
  return term(v->at,v->node,x);
}

static Symbol spoke_rotate(const SpokeDisk *d,Symbol x){
  return term(d->op,d->v->m,x);
}

static Symbol spoke_disk_positions(const SpokeDisk *d,Symbol x){
  Symbol C=d->v->center;
  return term(boolean.Or,set_in(x,C),term(boolean.Or,set_in(spoke_node(d->v,x),C),set_in(spoke_rotate(d,x),C)));
}

static Theorem spoke_disk_area_membership(const SpokeDisk *d,Symbol x){
  const SpokeBoundary *v=d->v;DefinitionState *s=v->s;
  ThmBody select=view(d->area,require_select(s));
  Theorem membership=set_select_membership(x,select.x,select.y);
  Theorem row=proof_congruence(boolean.And,proof_refl(set_in(x,v->darts)),fol_evaluate(x,select.y));
  row=proof_trans(membership,row);
  return proof_trans(row,fol_equal(get_thm(row)->f,both(set_in(x,v->darts),spoke_disk_positions(d,x))));
}

/* Positions are the center, the rim, and the forward node image of the center. */
static Theorem spoke_disk_area_put(const SpokeDisk *d,Symbol x,unsigned place,Theorem live,Theorem point){
  ThmBody pos=view(spoke_disk_positions(d,x),boolean.Or),tail=view(pos.y,boolean.Or);
  Theorem cases;
  if(place==0)cases=logic_or_intro(fol_align_conclusion(point,pos.x),pos.y,false);
  else{
    Theorem rest=logic_or_intro(fol_align_conclusion(point,place==1?tail.x:tail.y),place==1?tail.y:tail.x,place==2);
    cases=logic_or_intro(rest,pos.x,true);
  }
  return fol_rewrite_reverse(bool_implications_conjoin(live,cases),spoke_disk_area_membership(d,x));
}

static Theorem spoke_disk_minimal(const SpokeDisk *d,Symbol x,Theorem live){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(live)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,d->minimal),live));
  return apply(fact(v->s,"map-minimal-spoke-node",v->m,x,g),guard);
}

static Theorem spoke_disk_inv(const SpokeDisk *d,Symbol x,Theorem live){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(live)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),live);
  Theorem inverse=apply(fact(v->s,"map-node-inverse-normalized",v->m,x,g),guard);
  FolFold raw;
  fol_unfold_begin(&raw,d->op);
  inverse=fol_align_conclusion(inverse,eq_value(term(v->at,d->inverse,x),spoke_rotate(d,x)));
  fol_fold_end(&raw);
  return inverse;
}

static Theorem spoke_disk_range(const SpokeDisk *d,Symbol x,Theorem live){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(live)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),live));
  return apply(fact(v->s,"map-spoke-ring-range",pair(v->m,v->x),x,g),guard);
}

static Theorem spoke_disk_turn(const SpokeDisk *d,Symbol x,Theorem live,Theorem cases){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(live)->x,rot=spoke_rotate(d,x);
  ThmBody options=view(get_thm(cases)->y,boolean.Or),tail=view(options.y,boolean.Or);
  Theorem inverse=spoke_at(v,x,live),rotLive=logic_and_left(inverse);
  Theorem cancel=logic_and_left(logic_and_right(logic_and_right(inverse)));
  Theorem twice=logic_and_right(spoke_disk_minimal(d,x,live));
  Symbol a=both(g,options.x),h=both(g,options.y),b=both(h,tail.x),c=both(h,tail.y);
  Theorem first=spoke_move_point(v->center,logic_and_right(logic_assume(a)),logic_eq_symmetry(logic_weaken(a,cancel)));
  first=spoke_disk_area_put(d,rot,1,logic_weaken(a,rotLive),first);
  Theorem second=spoke_move_point(v->center,logic_and_right(logic_assume(b)),logic_eq_symmetry(logic_weaken(b,twice)));
  second=spoke_disk_area_put(d,rot,2,logic_weaken(b,rotLive),second);
  Theorem third=spoke_disk_area_put(d,rot,0,logic_weaken(c,rotLive),logic_and_right(logic_assume(c)));
  Theorem rest=logic_or_cases(logic_and_right(logic_assume(h)),second,third);
  return logic_or_cases(cases,first,rest);
}

static Theorem spoke_disk_center_closed(const SpokeDisk *d,Symbol x,Theorem center){
  const SpokeBoundary *v=d->v;DefinitionState *s=v->s;Symbol g=get_thm(center)->x,op=require_map_face_orbit(s);
  Symbol y=term(v->at,v->face,x);
  Theorem live=spoke_center_live(v,x,center),next=spoke_field_live(s,v->m,2,x,live);
  Theorem self=apply(fact(s,"orbit-self",pair(v->darts,v->face),y,g),next);
  FolFold raw;
  fol_unfold_begin(&raw,op);
  self=fol_align_conclusion(self,set_in(y,spoke_orbit(v,y)));
  fol_fold_end(&raw);
  Theorem same=chain(spoke_face_step(v,x,live),logic_eq_symmetry(spoke_center_class(v,x,center)));
  return spoke_move_set(y,self,same);
}

/* An F-step from the forward node image of the center reaches the rim. */
static Theorem spoke_disk_face_to_rim(const SpokeDisk *d,Symbol y,Theorem live,Theorem in){
  const SpokeBoundary *v=d->v;DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0;
  Symbol a=spoke_rotate(d,y),fy=term(v->at,v->face,y),space=pair(v->darts,v->face);
  Theorem perms=fact(s,"map-permutations",v->m,Y,g);
  Theorem F=logic_and_right(logic_and_right(logic_and_right(perms)));
  Theorem precondition=bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(F,in));
  FolFold raw;
  fol_unfold_begin(&raw,require_map_face_orbit(s));
  Theorem preimage=apply(fact(s,"orbit-predecessor",space,pair(v->x,a),g),precondition);
  Symbol p=fol_witness(get_thm(preimage)->y,true);
  Theorem prev=fol_exists_eliminate(preimage);
  Theorem pCenter=fol_align_conclusion(logic_and_left(prev),set_in(p,v->center));
  fol_fold_end(&raw);
  Theorem plain=logic_weaken(g,d->plain),valid=logic_weaken(g,v->valid);
  Theorem map=bool_implications_conjoin(valid,plain);
  Theorem pD=spoke_center_live(v,p,pCenter);
  Theorem pRow=apply(fact(s,"map-node-face-edge",v->m,p,g),bool_implications_conjoin(map,pD));
  Theorem yRow=apply(fact(s,"map-node-face-edge",v->m,y,g),bool_implications_conjoin(map,live));
  Theorem inverse=logic_and_left(logic_and_right(logic_and_right(spoke_at(v,y,live))));
  Theorem edge=chain(chain(logic_eq_symmetry(pRow),fol_object_congruence(logic_and_right(prev),
    term(v->at,ctx_lift(v->node),b))),inverse);
  Theorem edgeAt=fol_object_congruence(logic_eq_symmetry(edge),term(v->at,ctx_lift(v->edge),b));
  Theorem invol=fol_rewrite(plain,opened(require_map_plain(s),v->m,v->m));
  Theorem involution=logic_and_left(apply(fol_all_eliminate(invol,p),pD));
  Theorem equal=chain(chain(yRow,edgeAt),involution);
  Theorem nextCenter=spoke_move_point(v->center,pCenter,logic_eq_symmetry(equal));
  Theorem nextLive=spoke_field_live(s,v->m,2,y,live);
  return rewrite(nextCenter,logic_eq_symmetry(spoke_disk_range(d,fy,nextLive)));
}

static Theorem spoke_disk_false(Theorem positive,Theorem negative,Symbol goal){
  return logic_contradiction(fol_align_conclusion(positive,view(get_thm(negative)->y,boolean.Not).x),negative,goal);
}

static Theorem spoke_disk_face_closed(const SpokeDisk *d,Symbol x,Theorem live,Theorem cases,Theorem offRim){
  const SpokeBoundary *v=d->v;
  Symbol g=get_thm(live)->x,fx=term(v->at,v->face,x),goal=set_in(fx,d->area);
  ThmBody options=view(get_thm(cases)->y,boolean.Or),tail=view(options.y,boolean.Or);
  Symbol a=both(g,options.x),h=both(g,options.y),b=both(h,tail.x),c=both(h,tail.y);
  Theorem fxLive=spoke_field_live(v->s,v->m,2,x,live);
  Theorem first=spoke_disk_center_closed(d,x,logic_and_right(logic_assume(a)));
  first=spoke_disk_area_put(d,fx,0,logic_weaken(a,fxLive),first);
  Theorem second=rewrite(logic_and_right(logic_assume(b)),logic_eq_symmetry(spoke_disk_range(d,x,logic_weaken(b,live))));
  second=spoke_disk_false(second,logic_weaken(b,offRim),goal);
  Theorem third=spoke_disk_face_to_rim(d,x,logic_weaken(c,live),logic_and_right(logic_assume(c)));
  third=rewrite(third,spoke_disk_range(d,fx,logic_weaken(c,fxLive)));
  third=spoke_disk_area_put(d,fx,1,logic_weaken(c,fxLive),third);
  Theorem rest=logic_or_cases(logic_and_right(logic_assume(h)),second,third);
  return logic_or_cases(cases,first,rest);
}

static Theorem spoke_disk_seeds(const SpokeDisk *d,Symbol all,Theorem rimBelow){
  const SpokeBoundary *v=d->v;Symbol g=v->g,x=fol_witness(all,false),sx=spoke_rotate(d,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem bound=apply(truth(h,set_subset_eliminate(x,d->rim,v->darts)),logic_weaken(h,rimBelow));
  Theorem live=apply(bound,in);
  Theorem start=logic_and_left(spoke_at(v,x,live));
  Theorem inCenter=rewrite(in,spoke_disk_range(d,x,live));
  Theorem square=logic_and_right(spoke_disk_minimal(d,x,live));
  Theorem layer=spoke_move_point(v->center,inCenter,logic_eq_symmetry(square));
  Theorem placed=spoke_disk_area_put(d,sx,2,start,layer);
  Theorem seed=spoke_move_point(d->area,placed,logic_eq_symmetry(spoke_disk_inv(d,x,live)));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(seed,row.y)));
}

static Theorem spoke_disk_links(const SpokeDisk *d,Symbol all){
  const SpokeBoundary *v=d->v;DefinitionState *s=v->s;
  Symbol g=v->g,t=fol_witness(all,false),x=p0(t),y=p1(t);
  ThmBody row=view(get_thm(fol_evaluate(t,fol_body(all,false)))->f,boolean.Impl);
  ThmBody step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x),link=require_map_disk_link(s);
  Theorem data=logic_extract(k,row.x);
  Theorem start=fol_rewrite(logic_and_left(data),spoke_disk_area_membership(d,x));
  Theorem live=logic_and_left(start),cases=logic_and_right(start);
  Theorem off=fol_rewrite(logic_and_right(logic_assume(k)),opened(link,d->data,t));
  Theorem form=opened(require_map_clink(s),v->m,t);
  Theorem arcs=fol_rewrite(logic_and_right(off),form);
  ThmBody alternatives=view(get_thm(arcs)->y,boolean.Or);
  Symbol a=both(k,alternatives.x),b=both(k,alternatives.y);
  Theorem nodeArc=logic_and_right(logic_assume(a));
  Theorem yLive=logic_weaken(a,logic_and_right(data));
  Theorem backward=spoke_at(v,y,yLive);
  Theorem back=logic_and_right(logic_and_right(logic_and_right(backward)));
  Theorem move=fol_object_congruence(logic_eq_symmetry(nodeArc),term(d->op,ctx_lift(v->m),context.Bvar0));
  Theorem rotate=spoke_disk_turn(d,x,logic_weaken(a,live),logic_weaken(a,cases));
  Theorem inverse=spoke_move_point(d->area,rotate,chain(move,back));
  Theorem face=spoke_disk_face_closed(d,x,logic_weaken(b,live),logic_weaken(b,cases),logic_weaken(b,logic_and_left(off)));
  Theorem forward=spoke_move_point(d->area,face,logic_and_right(logic_assume(b)));
  Theorem reached=logic_or_cases(arcs,inverse,forward);
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(reached,step.y))));
}

static Theorem spoke_disk_region_bound(const SpokeDisk *d,Theorem rimBelow){
  const SpokeBoundary *v=d->v;Symbol g=v->g;
  Theorem least=fact(v->s,"map-disk-node-least",d->data,d->area,g);
  ThmBody need=view(view(get_thm(least)->y,boolean.Impl).x,boolean.And);
  Theorem seeds=spoke_disk_seeds(d,need.x,rimBelow);
  Theorem closed=spoke_disk_links(d,need.y);
  return apply(least,bool_implications_conjoin(seeds,closed));
}

static Theorem spoke_disk_node_value(const SpokeDisk *d,Symbol x,Theorem closure,Theorem in){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(in)->x;
  Theorem raw=fol_rewrite(logic_weaken(g,closure),opened(require_closed_under(v->s),d->region,v->node));
  return apply(fol_all_eliminate(raw,x),in);
}

static Theorem spoke_disk_rim_in(const SpokeDisk *d,Symbol y,Theorem below,Theorem in){
  Symbol g=get_thm(in)->x;
  return apply(apply(truth(g,set_subset_eliminate(y,d->rim,d->region)),logic_weaken(g,below)),in);
}

static Theorem spoke_disk_center_in(const SpokeDisk *d,Symbol x,Theorem in,Theorem below,Theorem closure){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(in)->x,sx=spoke_rotate(d,x);
  Theorem rim=spoke_ring_include(v,sx,x,in,truth(g,eq_reflexive(sx)));
  Theorem node=spoke_disk_node_value(d,sx,closure,spoke_disk_rim_in(d,sx,below,rim));
  Theorem source=spoke_at(v,x,spoke_center_live(v,x,in));
  Theorem back=logic_and_left(logic_and_right(logic_and_right(source)));
  return spoke_move_point(d->region,node,back);
}

static Theorem spoke_disk_center_off_band(const SpokeDisk *d,Symbol y,Theorem center){
  const SpokeBoundary *v=d->v;DefinitionState *s=v->s;
  Symbol h=get_thm(center)->x,band=set_in(y,d->band),local=both(h,band);
  Theorem yCenter=logic_weaken(local,center);
  Theorem yD=spoke_center_live(v,y,yCenter);
  Theorem guard=bool_implications_conjoin(logic_weaken(local,v->valid),bool_implications_conjoin(logic_weaken(local,v->anchor),yD));
  Theorem law=apply(fact(s,"map-spoke-ring-band",pair(v->m,v->x),y,local),guard);
  Theorem adj=rewrite(logic_and_right(logic_assume(local)),law);
  Theorem adjacency=opened(require_map_face_adjacent(s),v->m,pair(v->x,y));
  Theorem exists=fol_rewrite(adj,adjacency);
  Symbol a=fol_witness(get_thm(exists)->y,true),edge=term(v->at,v->edge,a);
  Theorem data=fol_exists_eliminate(exists),aIn=logic_and_left(data);
  Theorem aLive=spoke_center_live(v,a,aIn);
  Theorem mateIn=spoke_move_set(edge,logic_and_right(data),logic_eq_symmetry(spoke_center_class(v,y,yCenter)));
  Theorem aFace=spoke_center_class(v,a,aIn),mateFace=spoke_center_class(v,edge,mateIn);
  Theorem coincide=chain(logic_eq_symmetry(aFace),mateFace);
  Theorem different=apply(fact(s,"map-edge-face-distinct",v->m,a,local),
    bool_implications_conjoin(logic_weaken(local,v->valid),bool_implications_conjoin(logic_weaken(local,d->bridge),aLive)));
  Theorem contradiction=spoke_disk_false(coincide,different,boolean.False);
  Theorem definition=boolean_equation(term(boolean.Impl,band,boolean.False),unary(boolean.Not,band),1,&band);
  return fol_rewrite(logic_curry(contradiction),definition);
}

static Theorem spoke_disk_zone_membership(const SpokeBoundary *v,Symbol op,Symbol y){
  Theorem def=opened(op,v->m,v->ring);
  ThmBody raw=view(get_thm(def)->f,require_select(v->s));
  Theorem exposed=proof_congruence(sets.In,proof_refl(y),def);
  Theorem rule=set_select_membership(y,raw.x,raw.y);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(y,raw.x)),fol_evaluate(y,raw.y));
  return proof_trans(proof_trans(exposed,rule),test);
}

static Theorem spoke_disk_strict_membership(const SpokeDisk *d,Symbol y){
  return spoke_disk_zone_membership(d->v,require_map_disk_face_interior(d->v->s),y);
}

static Theorem spoke_disk_self(const SpokeDisk *d,Symbol y,Theorem live){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(live)->x;
  Theorem self=apply(fact(v->s,"orbit-self",pair(v->darts,v->face),y,g),live);
  FolFold raw;
  fol_unfold_begin(&raw,require_map_face_orbit(v->s));
  self=fol_align_conclusion(self,set_in(y,spoke_orbit(v,y)));
  fol_fold_end(&raw);
  return self;
}

static Theorem spoke_disk_strict_forward(const SpokeDisk *d,Symbol y,Theorem member,Theorem bounds){
  const SpokeBoundary *v=d->v;Symbol g=get_thm(member)->x;
  Theorem parts=fol_rewrite(member,spoke_disk_strict_membership(d,y));
  Theorem bound=apply(truth(g,set_subset_eliminate(y,d->region,d->area)),logic_weaken(g,bounds));
  Theorem area=fol_rewrite(apply(bound,logic_and_left(parts)),spoke_disk_area_membership(d,y));
  Theorem live=logic_and_left(area),positions=logic_and_right(area);
  Theorem offBand=fol_align_conclusion(logic_and_right(parts),unary(boolean.Not,set_in(y,d->band)));
  ThmBody options=view(get_thm(positions)->y,boolean.Or),tail=view(options.y,boolean.Or);
  Symbol a=both(g,options.x),h=both(g,options.y),b=both(h,tail.x),c=both(h,tail.y);
  Theorem first=logic_and_right(logic_assume(a));
  Theorem at=rewrite(logic_and_right(logic_assume(b)),logic_eq_symmetry(spoke_disk_range(d,y,logic_weaken(b,live))));
  Theorem on=spoke_band_include(v,y,y,at,spoke_disk_self(d,y,logic_weaken(b,live)));
  Theorem second=spoke_disk_false(on,logic_weaken(b,offBand),set_in(y,v->center));

  Symbol fy=term(v->at,v->face,y);
  Theorem yLive=logic_weaken(c,live);
  Theorem fRim=spoke_disk_face_to_rim(d,y,yLive,logic_and_right(logic_assume(c)));
  Theorem same=logic_eq_symmetry(spoke_face_step(v,y,yLive));
  Theorem face=spoke_move_set(y,spoke_disk_self(d,y,yLive),same);
  Theorem with=spoke_band_include(v,y,fy,fRim,face);
  Theorem third=spoke_disk_false(with,logic_weaken(c,offBand),set_in(y,v->center));
  Theorem rest=logic_or_cases(logic_and_right(logic_assume(h)),second,third);
  return logic_or_cases(positions,first,rest);
}

static Theorem spoke_disk_strict_backward(const SpokeDisk *d,Symbol y,Theorem center,Theorem below,Theorem closure){
  Theorem on=spoke_disk_center_in(d,y,center,below,closure);
  Theorem off=spoke_disk_center_off_band(d,y,center);
  return fol_rewrite_reverse(bool_implications_conjoin(on,off),spoke_disk_strict_membership(d,y));
}

static Theorem spoke_disk_interior(const SpokeBoundary *v,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,op=require_map_spoke(s);
  Symbol rim=spoke_rim(v),region=term(require_map_disk_node_region(s),v->m,v->ring);
  Symbol strict=term(require_map_disk_face_interior(s),v->m,v->ring);
  Theorem eligible=apply(fact(s,"minimal-map-eligible",v->m,Y,g),minimal);
  Theorem geom=fol_rewrite(eligible,opened(require_map_eligible(s),v->m,v->m));
  Theorem tail=logic_and_right(geom);
  SpokeDisk d={.v=v,.op=op,.region=region,.strict=strict,.band=spoke_face_band(v),.rim=rim,.data=pair(v->m,v->ring),
    .inverse=unary(require_inverse(s),v->node),.minimal=minimal,.bridge=logic_and_left(tail),
    .plain=logic_and_left(logic_and_right(tail))};
  Symbol center=ctx_lift(v->center);
  Symbol pred=term(boolean.Or,set_in(b,center),term(boolean.Or,
    set_in(term(v->at,ctx_lift(v->node),b),center),set_in(term(op,ctx_lift(v->m),b),center)));
  d.area=set_select(v->darts,pred);
  Theorem rD=spoke_rim_subset(v),bound=spoke_disk_region_bound(&d,rD);
  Theorem closure=apply(fact(s,"map-disk-node-closed",d.data,Y,g),bool_implications_conjoin(v->valid,rD));
  Theorem rRegion=logic_and_left(closure),node=logic_and_left(logic_and_right(closure));
  Symbol y=set_subset_witness(strict,v->center),z=set_subset_witness(v->center,strict);
  Theorem in=logic_and_right(logic_assume(both(g,set_in(y,strict))));
  Theorem out=logic_and_right(logic_assume(both(g,set_in(z,v->center))));
  Theorem forward=spoke_disk_strict_forward(&d,y,in,bound);
  Theorem backward=spoke_disk_strict_backward(&d,z,out,rRegion,node);
  Theorem first=set_subset_intro(strict,v->center,logic_curry(forward));
  Theorem second=set_subset_intro(v->center,strict,logic_curry(backward));
  return fol_rewrite(bool_implications_conjoin(first,second),set_extensionality(strict,v->center));
}
