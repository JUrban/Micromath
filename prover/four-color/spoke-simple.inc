static Theorem spoke_rim_subset(const SpokeBoundary *v){
  Symbol rim=spoke_rim(v),y=set_subset_witness(rim,v->darts),h=both(v->g,set_in(y,rim));
  SpokePoint origin=spoke_ring_point(v,y,logic_and_right(logic_assume(h)));
  return set_subset_intro(rim,v->darts,logic_curry(origin.live));
}

static Theorem spoke_face_step(const SpokeBoundary *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,op=require_map_face_orbit(s);
  Theorem valid=logic_weaken(g,v->valid);
  Theorem rule=four_color_normalization_identity(require_to_finite_map(s),v->m);
  Theorem normalized=bool_implication_transitive(fol_align_conclusion(valid,get_thm(rule)->x),rule);
  Theorem carrier=four_color_raw_map_field(s,require_map_darts(s),v->m,p0(v->m),normalized);
  Theorem on=spoke_move_set(x,live,carrier);
  Theorem equal=apply(fact(s,"map-face-orbit-step",v->m,x,g),bool_implications_conjoin(valid,on));
  return fol_align_conclusion(equal,eq_value(term(op,v->m,term(v->at,v->face,x)),term(op,v->m,x)));
}

static Theorem spoke_face_mate(const SpokeBoundary *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,b=context.Bvar0,op=require_map_face_orbit(s);
  Theorem edge=spoke_field_live(s,v->m,0,x,live);
  Symbol spoke=require_map_spoke(s);
  Theorem value=exact(g,opened(spoke,v->m,x));
  Theorem face=spoke_face_step(v,term(v->at,v->edge,x),edge);
  FolFold raw[3];
  fol_unfold_begin(&raw[0],spoke);
  fol_unfold_begin(&raw[1],require_map_edge(s));
  fol_unfold_begin(&raw[2],require_map_face(s));
  Theorem result=chain(fol_object_congruence(value,term(op,ctx_lift(v->m),b)),face);
  for(unsigned i=3;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem spoke_center_class(const SpokeBoundary *v,Symbol x,Theorem central){
  DefinitionState *s=v->s;Symbol g=get_thm(central)->x,op=require_map_face_orbit(s),space=pair(v->darts,v->face);
  Theorem perms=fact(s,"map-permutations",v->m,Y,g);
  Theorem perm=logic_and_right(logic_and_right(logic_and_right(perms)));
  FolFold raw;
  fol_unfold_begin(&raw,op);
  Theorem equal=apply(fact(s,"orbit-equal",space,pair(v->x,x),g),
    bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(perm,central)));
  equal=fol_align_conclusion(equal,eq_value(v->center,term(op,v->m,x)));
  fol_fold_end(&raw);
  return equal;
}

static Theorem spoke_injective_row(const SpokeOrder *c,const SpokeEntry *a,const SpokeEntry *b,Theorem same){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(same)->x,hole=context.Bvar0,op=require_map_face_orbit(s),fnDomain=require_function_domain(s);
  Symbol F=term(op,ctx_lift(v->m),hole);
  Theorem aEdge=chain(fol_object_congruence(a->value,F),spoke_face_mate(v,a->center,a->centralLive));
  Theorem bEdge=chain(fol_object_congruence(b->value,F),spoke_face_mate(v,b->center,b->centralLive));
  Theorem edgeFaces=chain(chain(logic_eq_symmetry(aEdge),same),bEdge);
  Theorem faceA=spoke_center_class(v,a->center,a->central),faceB=spoke_center_class(v,b->center,b->central);
  Theorem centerFaces=chain(logic_eq_symmetry(faceA),faceB);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),
    bool_implications_conjoin(a->centralLive,bool_implications_conjoin(b->centralLive,bool_implications_conjoin(centerFaces,edgeFaces)))));
  Theorem point=apply(fact(s,"map-double-dart",v->m,pair(a->center,b->center),g),guard);
  Theorem domain=apply(list(s,"list-length-valid",c->w,Y,g),logic_weaken(g,c->wordTyped));
  Theorem positions=bool_implications_conjoin(spoke_move_set(a->j,a->reflected,domain),spoke_move_set(b->j,b->reflected,domain));
  FolFold raw[6];
  fol_unfold_begin(&raw[0],require_injective_function(s));
  fol_unfold_begin(&raw[1],fnDomain);
  fol_unfold_begin(&raw[2],v->at);
  fol_unfold_begin(&raw[3],require_function(s));
  fol_unfold_begin(&raw[4],require_relation(s));
  fol_unfold_begin(&raw[5],require_inverse(s));
  Theorem reflected=apply(truth(g,fun_injective_values(c->w,a->j,b->j)),
    bool_implications_conjoin(logic_weaken(g,c->injective),bool_implications_conjoin(positions,point)));
  for(unsigned i=6;i-->0;)fol_fold_end(&raw[i]);
  Theorem cancel=fol_object_congruence(reflected,term(c->reflect,ctx_lift(c->oldLength),hole));
  Theorem left=spoke_reflected(c,"ring-reverse-index-involution",a->i,a->index);
  Theorem right=spoke_reflected(c,"ring-reverse-index-involution",b->i,b->index);
  return chain(chain(logic_eq_symmetry(left),cancel),right);
}

static Theorem spoke_graph_injective(DefinitionState *s,Symbol domain,Symbol body,Theorem rows){
  Symbol g=get_thm(rows)->x,inj=require_injective_function(s),graph=require_function_graph(s);
  FolFold raw[5];
  fol_unfold_begin(&raw[0],inj);
  fol_unfold_begin(&raw[1],require_function(s));
  fol_unfold_begin(&raw[2],require_relation(s));
  fol_unfold_begin(&raw[3],require_inverse(s));
  fol_unfold_begin(&raw[4],graph);
  Theorem result=apply(truth(g,fun_graph_injective(s,domain,body)),rows);
  result=fol_align_conclusion(result,unary(inj,term(graph,domain,body)));
  for(unsigned i=5;i-->0;)fol_fold_end(&raw[i]);
  return result;
}

static Theorem spoke_ring_face_injection(const SpokeOrder *c,Symbol graph,Theorem len){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  ThmBody def=view(graph,require_function_graph(s));
  Symbol g=v->g,all=fun_graph_injectivity_predicate(def.x,def.y),point=fol_witness(all,false),i=p0(point),j=p1(point);
  ThmBody row=view(get_thm(fol_evaluate(point,fol_body(all,false)))->f,boolean.Impl);
  ThmBody test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x),op=require_map_face_orbit(s);
  Theorem bounds=logic_extract(k,row.x),length=logic_weaken(k,len);
  SpokeEntry a=spoke_entry(c,i,spoke_move_set(i,logic_and_left(bounds),length));
  SpokeEntry b=spoke_entry(c,j,spoke_move_set(j,logic_and_right(bounds),length));
  Theorem equal=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(op,v->m,a.rim),term(op,v->m,b.rim)));
  Theorem result=spoke_injective_row(c,&a,&b,equal);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,test.y))));
  return spoke_graph_injective(s,def.x,def.y,rows);
}

static Theorem spoke_ring_link_row(const SpokeOrder *c,Symbol all,Theorem len){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol i=fol_witness(all,false),g=v->g;
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),op=require_map_face_orbit(s),b=context.Bvar0;
  Theorem bound=spoke_move_set(i,logic_and_right(logic_assume(h)),logic_weaken(h,len));
  Symbol j=spoke_next(s,c->length,i);
  Theorem jBound=apply(list(s,"list-cyclic-index",v->ring,i,h),bound);
  SpokeEntry point=spoke_entry(c,i,bound),succ=spoke_entry(c,j,jBound);
  Theorem guard=bool_implications_conjoin(logic_weaken(h,v->valid),bool_implications_conjoin(logic_weaken(h,c->minimal),
    bool_implications_conjoin(logic_weaken(h,v->anchor),bound)));
  Theorem next=apply(fact(s,"map-spoke-ring-next",pair(v->m,v->x),i,h),guard);
  Theorem sLive=logic_and_left(spoke_at(v,point.rim,point.rimLive));
  Theorem face=chain(spoke_face_step(v,term(c->spoke,v->m,point.rim),sLive),spoke_face_mate(v,point.rim,point.rimLive));
  Theorem at=fol_object_congruence(next,term(op,ctx_lift(v->m),b));
  Theorem same=logic_eq_symmetry(chain(at,face));
  Theorem typed=bool_implications_conjoin(point.rimLive,bool_implications_conjoin(succ.rimLive,same));
  Theorem link=apply(fact(s,"map-rlink-ring-from-face-match",v->m,pair(point.rim,succ.rim),h),typed);
  Symbol si=unary(require_natural_successor(s),i);
  Theorem index=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,len)),
    ite(eq_value(ctx_lift(si),b),boolean.False,ctx_lift(si)));
  Symbol body=term(require_map_rlink(s),ctx_lift(v->m),
    pair(ctx_lift(point.rim),term(v->at,ctx_lift(c->r),b)));
  Theorem out=rewrite(link,fol_object_congruence(index,body));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(out,row.y)));
}

static Theorem spoke_ring_simple(const SpokeBoundary *v,Theorem minimal){
  DefinitionState *s=v->s;
  SpokeOrder c=spoke_order(v,minimal);
  Theorem len=list(s,"list-length-normalized",v->ring,Y,v->g);
  Theorem definition=opened(require_map_simple_rlink_ring(s),v->m,v->ring);
  Symbol goal=get_thm(definition)->f;
  ThmBody row=view(goal,boolean.And),parts=view(row.y,boolean.And);
  Symbol graph=view(parts.x,require_injective_function(s)).x;
  Theorem carrier=spoke_rim_subset(v);
  Theorem injection=spoke_ring_face_injection(&c,graph,len);
  Theorem links=spoke_ring_link_row(&c,parts.y,len);
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(carrier,
    bool_implications_conjoin(injection,links)),goal),definition);
}
