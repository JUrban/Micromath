typedef struct {
  const EmbeddingPerimeter *p;
  Symbol old,word,normal,n,nn,range,body,faceOrbit,len;
  Theorem typed,oldTyped,length,normalLength,identity,oldRows,image;
} EmbeddingEdgeWord;

typedef struct {
  Symbol i,old,current,edge;
  Theorem index,on,live,edgeLive,value;
} EdgeWordEntry;

static Symbol perimeter_edge(const EmbeddingPerimeter *p,Symbol x){return term(p->at,p->edge,x);}

static Theorem perimeter_edge_live(const EmbeddingPerimeter *p,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem closed=apply(fact(p->s,"permutation-closed-carrier",p->darts,p->edge,g),logic_weaken(g,p->edgePerm));
  return perimeter_closed_value(p,p->darts,p->edge,x,closed,live);
}

static Theorem perimeter_products(const EmbeddingPerimeter *p,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  return apply(fact(p->s,"map-rotation-products",p->m,x,g),bool_implications_conjoin(logic_weaken(g,p->valid),live));
}

static Symbol edge_word_face(const EmbeddingEdgeWord *w,Symbol x){return term(w->faceOrbit,w->p->m,x);}

static Theorem edge_word_face_move(const EmbeddingEdgeWord *w,Theorem equal){
  return fol_object_congruence(equal,term(w->faceOrbit,ctx_lift(w->p->m),context.Bvar0));
}

static Symbol edge_word_next(DefinitionState *s,Symbol n,Symbol i){
  Symbol successor=unary(require_natural_successor(s),i);
  return ite(eq_value(successor,n),boolean.False,successor);
}

static EmbeddingEdgeWord embedding_edge_word(const EmbeddingPerimeter *p){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->simple)->x,b=context.Bvar0,at=p->at,E=p->edge,norm=require_to_list(s),len=require_list_length(s);
  Symbol body=term(at,ctx_lift(E),b),old=unary(norm,p->r),w=term(require_list_map(s),p->r,body),q=unary(norm,w);
  Theorem typed=perimeter_list(s,"list-map-valid",p->r,body,g);
  Theorem identity=apply(perimeter_list(s,"to-list-identity",w,Y,g),typed);
  Theorem lenNow=perimeter_list(s,"list-map-length",p->r,body,g);
  Theorem oldLen=perimeter_list(s,"list-length-normalized",p->r,Y,g);
  Theorem normalized=fol_object_congruence(identity,unary(len,b));
  Theorem length=chain(chain(normalized,lenNow),logic_eq_symmetry(oldLen));
  Symbol image=require_function_image(s);
  Theorem imageShape=fol_object_congruence(identity,unary(image,b));
  Theorem imageLaw=chain(imageShape,perimeter_list(s,"list-map-image",p->r,body,g));
  Theorem simple=fol_rewrite(p->simple,opened(require_map_simple_ring(s),p->m,p->r));
  return (EmbeddingEdgeWord){.p=p,.old=old,.word=w,.normal=q,.n=unary(len,old),.nn=unary(len,q),
    .range=unary(image,q),.body=body,.faceOrbit=require_map_face_orbit(s),.len=len,.typed=typed,
    .oldTyped=perimeter_list(s,"to-list-valid",p->r,Y,g),.length=lenNow,.normalLength=length,.identity=identity,
    .oldRows=logic_and_right(logic_and_right(simple)),.image=imageLaw};
}

static Theorem edge_word_bound(Symbol i,Theorem in,Theorem equal){
  return rewrite(in,logic_eq_argument(sets.In,equal,i,true));
}

static EdgeWordEntry edge_word_entry(const EmbeddingEdgeWord *w,Symbol i,Theorem bound){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(bound)->x,b=context.Bvar0,x=term(p->at,w->old,i),y=term(p->at,w->normal,i);
  Symbol e=perimeter_edge(p,x);
  Theorem toLength=edge_word_bound(i,bound,perimeter_list(s,"list-length-normalized",p->r,Y,g));
  Theorem read=apply(perimeter_list(s,"list-map-value",pair(p->r,i),w->body,g),toLength);
  Theorem at=fol_object_congruence(logic_weaken(g,w->identity),term(p->at,b,ctx_lift(i)));
  Theorem value=fol_align_conclusion(chain(at,read),eq_value(y,e));
  Theorem on=list_index_range(s,w->old,i,logic_weaken(g,w->oldTyped),bound);
  Theorem live=perimeter_dart(p,x,on);
  Theorem eLive=perimeter_edge_live(p,x,live);
  return (EdgeWordEntry){.i=i,.old=x,.current=y,.edge=e,.value=value,.index=bound,.on=on,.live=live,.edgeLive=eLive};
}

static Theorem edge_word_has_image(const EmbeddingEdgeWord *w,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,image=set_image(w->p->rim,w->body);
  Theorem show=rewrite(in,logic_eq_argument(sets.In,logic_weaken(g,w->image),x,true));
  return fol_rewrite(fol_align_conclusion(show,set_in(x,image)),set_image_membership(x,w->p->rim,w->body));
}

static Theorem edge_word_at_image(const EmbeddingEdgeWord *w,Symbol x,Theorem before){
  Symbol g=get_thm(before)->x,y=perimeter_edge(w->p,x);
  Theorem def=set_image_membership(y,w->p->rim,w->body);
  Theorem at=exact(g,proof_symm(fol_value(x,w->body)));
  Theorem image=fol_rewrite_reverse(fol_exists_intro(get_thm(def)->f,x,bool_implications_conjoin(before,at)),def);
  return rewrite(image,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(g,w->image)),y,true));
}

static Theorem edge_word_range(const EmbeddingEdgeWord *w){
  const EmbeddingPerimeter *p=w->p;
  Symbol g=get_thm(p->simple)->x,y=set_subset_witness(w->range,p->darts),h=both(g,set_in(y,w->range));
  Theorem exists=edge_word_has_image(w,y,logic_and_right(logic_assume(h)));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem data=fol_exists_eliminate(exists),xLive=perimeter_dart(p,x,logic_and_left(data));
  Theorem eLive=perimeter_edge_live(p,x,xLive),same=fol_align_conclusion(logic_and_right(data),eq_value(y,perimeter_edge(p,x)));
  Theorem member=rewrite(eLive,logic_eq_argument(sets.In,logic_eq_symmetry(same),p->darts,false));
  return set_subset_intro(w->range,p->darts,logic_curry(member));
}

static Theorem edge_word_predecessor(const EmbeddingPerimeter *p,Symbol x,Theorem live,Theorem on,Theorem inverse){
  Symbol g=get_thm(on)->x,m=p->m,n=unary(require_inverse(p->s),p->node);
  Theorem def=apply(fact(p->s,"map-node-inverse-normalized",m,x,g),bool_implications_conjoin(logic_weaken(g,p->valid),live));
  Theorem in=perimeter_closed_value(p,p->rim,n,x,inverse,on);
  return rewrite(in,logic_eq_argument(sets.In,def,p->rim,false));
}

static Theorem edge_word_indices_equal(const EmbeddingEdgeWord *w,EdgeWordEntry a,EdgeWordEntry b,Theorem match){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(match)->x,fa=term(p->at,p->face,a.edge),fb=term(p->at,p->face,b.edge);
  Theorem inverse=perimeter_node_inverse(p,a.old,a.on);
  Theorem aOn=edge_word_predecessor(p,a.old,a.live,a.on,inverse),bOn=edge_word_predecessor(p,b.old,b.live,b.on,inverse);
  Theorem aFace=chain(edge_word_face_move(w,a.value),logic_eq_symmetry(perimeter_face_step(p,a.edge,a.edgeLive)));
  Theorem bFace=chain(edge_word_face_move(w,b.value),logic_eq_symmetry(perimeter_face_step(p,b.edge,b.edgeLive)));
  Theorem same=chain(chain(logic_eq_symmetry(aFace),match),bFace);
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->simple),bool_implications_conjoin(aOn,bool_implications_conjoin(bOn,same)));
  Theorem equal=apply(fact(s,"map-simple-node-ring-face-unique",pair(p->m,p->r),pair(fa,fb),g),data);
  Theorem moved=fol_object_congruence(equal,term(p->at,ctx_lift(p->node),context.Bvar0));
  Theorem an=logic_and_left(perimeter_products(p,a.old,a.live)),bn=logic_and_left(perimeter_products(p,b.old,b.live));
  Theorem sameOld=chain(chain(logic_eq_symmetry(an),moved),bn);
  Theorem inputs=bool_implications_conjoin(logic_weaken(g,p->simple),bool_implications_conjoin(a.index,b.index));
  Theorem indices=apply(fact(s,"map-simple-node-ring-face-indices",pair(p->m,p->r),pair(a.i,b.i),g),inputs);
  return rewrite(edge_word_face_move(w,sameOld),indices);
}

static Theorem edge_word_injective(const EmbeddingEdgeWord *w,Symbol graph){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(p->simple)->x;
  ThmBody args=view(graph,require_function_graph(s));
  Symbol all=fun_graph_injectivity_predicate(args.x,args.y),pnt=fol_witness(all,false),i=p0(pnt),j=p1(pnt);
  ThmBody row=view(get_thm(fol_evaluate(pnt,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),test.x);
  Theorem bounds=logic_extract(h,row.x),length=logic_weaken(h,w->normalLength);
  EdgeWordEntry a=edge_word_entry(w,i,edge_word_bound(i,logic_and_left(bounds),length));
  EdgeWordEntry b=edge_word_entry(w,j,edge_word_bound(j,logic_and_right(bounds),length));
  Theorem same=fol_align_conclusion(logic_and_right(logic_assume(h)),eq_value(edge_word_face(w,a.current),edge_word_face(w,b.current)));
  Theorem equal=edge_word_indices_equal(w,a,b,same);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(equal,test.y))));
  Symbol inv=require_injective_function(s),rawOps[]={inv,require_function(s),require_relation(s),require_inverse(s),require_function_graph(s)};
  FolFold scopes[sizeof(rawOps)/sizeof(*rawOps)];
  for(unsigned k=0;k<sizeof(rawOps)/sizeof(*rawOps);++k)fol_unfold_begin(&scopes[k],rawOps[k]);
  Theorem result=apply(truth(g,fun_graph_injective(s,args.x,args.y)),rows);
  result=fol_align_conclusion(result,unary(inv,graph));
  for(unsigned k=sizeof(rawOps)/sizeof(*rawOps);k-->0;)fol_fold_end(&scopes[k]);
  return result;
}

static Theorem edge_word_next_face(const EmbeddingEdgeWord *w,Symbol x,Symbol y,Theorem live,Theorem eLive,Theorem next){
  const EmbeddingPerimeter *p=w->p;
  Symbol b=context.Bvar0,e=perimeter_edge(p,y);
  Theorem cycle=logic_and_left(logic_and_right(perimeter_products(p,x,live)));
  Theorem def=fol_object_congruence(next,term(p->at,ctx_lift(p->face),term(p->at,ctx_lift(p->edge),b)));
  Theorem named=chain(logic_eq_symmetry(def),cycle);
  return chain(logic_eq_symmetry(perimeter_face_step(p,e,eLive)),edge_word_face_move(w,named));
}

static Theorem edge_word_rows(const EmbeddingEdgeWord *w,Symbol all){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(p->simple)->x,b=context.Bvar0,i=fol_witness(all,false),next=edge_word_next(s,w->n,i);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem bound=edge_word_bound(i,logic_and_right(logic_assume(h)),logic_weaken(h,w->normalLength));
  Theorem nextBound=apply(perimeter_list(s,"list-cyclic-index",w->old,i,h),bound);
  EdgeWordEntry a=edge_word_entry(w,i,bound),d=edge_word_entry(w,next,nextBound);
  Theorem source=chain(fol_object_congruence(a.value,term(p->at,ctx_lift(p->edge),b)),perimeter_edge_returns(p,a.old,a.live));
  Theorem nodeStep=apply(fol_all_eliminate(logic_weaken(h,w->oldRows),i),bound);
  Theorem face=edge_word_next_face(w,a.old,d.old,a.live,d.edgeLive,nodeStep);
  Theorem endpoint=chain(edge_word_face_move(w,d.value),face);
  Theorem same=chain(edge_word_face_move(w,source),logic_eq_symmetry(endpoint));
  Theorem aLive=rewrite(a.edgeLive,logic_eq_argument(sets.In,logic_eq_symmetry(a.value),p->darts,false));
  Theorem dLive=rewrite(d.edgeLive,logic_eq_argument(sets.In,logic_eq_symmetry(d.value),p->darts,false));
  Theorem data=bool_implications_conjoin(aLive,bool_implications_conjoin(dLive,same));
  Theorem link=apply(fact(s,"map-rlink-ring-from-face-match",p->m,pair(a.current,d.current),h),data);
  Symbol rule=require_map_rlink(s),s_i=unary(require_natural_successor(s),i);
  Theorem change=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,w->normalLength)),
    ite(eq_value(ctx_lift(s_i),b),boolean.False,ctx_lift(s_i)));
  Theorem at=fol_object_congruence(change,term(rule,ctx_lift(p->m),pair(ctx_lift(a.current),term(p->at,ctx_lift(w->normal),b))));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(rewrite(link,at),row.y)));
}

static Theorem edge_word_simple(const EmbeddingEdgeWord *w){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol op=require_map_simple_rlink_ring(s);
  Theorem definition=opened(op,p->m,w->word);
  ThmBody shape=view(get_thm(definition)->f,boolean.And),fields=view(shape.y,boolean.And);
  Symbol graph=view(fields.x,require_injective_function(s)).x;
  Theorem cover=edge_word_range(w),injection=edge_word_injective(w,graph),cycle=edge_word_rows(w,fields.y);
  return fol_rewrite_reverse(bool_implications_conjoin(cover,bool_implications_conjoin(injection,cycle)),definition);
}

static Theorem perimeter_band_member(const EmbeddingPerimeter *p,Symbol r,Symbol x){
  Theorem openedBand=opened(require_map_face_band(p->s),p->m,r);
  ThmBody def=view(get_thm(openedBand)->f,sets.Iunion);
  Theorem member=proof_congruence(sets.In,proof_refl(x),openedBand);
  return proof_trans(member,set_iunion_membership(x,def.x,def.y));
}

static Theorem edge_word_band_to_original(const EmbeddingEdgeWord *w){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(p->simple)->x,m=p->m,op=require_map_face_band(s),newBand=term(op,m,w->word),oldBand=term(op,m,p->r);
  Symbol y=set_subset_witness(newBand,oldBand),h=both(g,set_in(y,newBand));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem covered=fol_rewrite(in,perimeter_band_member(p,w->word,y));
  Symbol x=fol_witness(get_thm(covered)->y,true);
  Theorem classes=fol_exists_eliminate(covered),exists=edge_word_has_image(w,x,logic_and_left(classes));
  Symbol a=fol_witness(get_thm(exists)->y,true),e=perimeter_edge(p,a),pre=term(p->at,p->face,e);
  Theorem data=fol_exists_eliminate(exists),aOn=logic_and_left(data),aLive=perimeter_dart(p,a,aOn);
  Theorem inverse=perimeter_node_inverse(p,a,aOn),preOn=edge_word_predecessor(p,a,aLive,aOn,inverse);
  Theorem match=fol_align_conclusion(logic_and_right(data),eq_value(x,e));
  Theorem step=perimeter_face_step(p,e,perimeter_edge_live(p,a,aLive));
  Theorem equal=chain(edge_word_face_move(w,match),logic_eq_symmetry(step));
  Theorem moved=rewrite(logic_and_right(classes),logic_eq_argument(sets.In,equal,y,true));
  Theorem def=perimeter_band_member(p,p->r,y);
  Theorem point=fol_exists_intro(get_thm(def)->f,pre,bool_implications_conjoin(preOn,moved));
  return set_subset_intro(newBand,oldBand,logic_curry(fol_rewrite_reverse(point,def)));
}

static Theorem edge_word_band_from_original(const EmbeddingEdgeWord *w){
  const EmbeddingPerimeter *p=w->p;DefinitionState *s=p->s;
  Symbol g=get_thm(p->simple)->x,m=p->m,op=require_map_face_band(s),newBand=term(op,m,w->word),oldBand=term(op,m,p->r);
  Symbol y=set_subset_witness(oldBand,newBand),h=both(g,set_in(y,oldBand));
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),perimeter_band_member(p,p->r,y));
  Symbol x=fol_witness(get_thm(exists)->y,true),n=term(p->at,p->node,x),e=perimeter_edge(p,n);
  Theorem data=fol_exists_eliminate(exists),on=logic_and_left(data),live=perimeter_dart(p,x,on);
  Theorem next=perimeter_closed_value(p,p->rim,p->node,x,perimeter_node_closed(p,x,on),on);
  Theorem nextLive=perimeter_dart(p,n,next);
  Theorem in=edge_word_at_image(w,n,next);
  Theorem stage=logic_and_left(logic_and_right(perimeter_products(p,x,live)));
  Theorem face=chain(logic_eq_symmetry(perimeter_face_step(p,e,perimeter_edge_live(p,n,nextLive))),edge_word_face_move(w,stage));
  Theorem moved=rewrite(logic_and_right(data),logic_eq_argument(sets.In,logic_eq_symmetry(face),y,true));
  Theorem def=perimeter_band_member(p,w->word,y);
  Theorem point=fol_exists_intro(get_thm(def)->f,e,bool_implications_conjoin(in,moved));
  return set_subset_intro(oldBand,newBand,logic_curry(fol_rewrite_reverse(point,def)));
}

static Theorem edge_word_ring(const EmbeddingPerimeter *p){
  EmbeddingEdgeWord w=embedding_edge_word(p);
  Symbol op=require_map_face_band(p->s),a=term(op,p->m,w.word),b=term(op,p->m,p->r);
  Theorem simple=edge_word_simple(&w);
  Theorem inside=edge_word_band_to_original(&w),outside=edge_word_band_from_original(&w);
  Theorem band=fol_rewrite(bool_implications_conjoin(inside,outside),set_extensionality(a,b));
  return bool_implications_conjoin(w.typed,bool_implications_conjoin(w.length,bool_implications_conjoin(simple,band)));
}
