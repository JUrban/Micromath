typedef struct {
  const SewMatch *match;
  Symbol body[2],mapped[2],rev;
  Theorem rows,seamLength,mappedLength[2];
} SewBoundary;

static Theorem sew_mapped_value(const SewBoundary *c,unsigned side,Symbol i,Theorem in){
  const SewSide *q=side?&c->match->rem:&c->match->disk;
  const DiskRegion *v=&q->v;DefinitionState *s=v->s;Symbol g=get_thm(in)->x;
  Theorem length=list(s,"list-length-normalized",v->r,Y,g);
  Theorem idx=move_set(i,in,length);
  Theorem at=apply(list(s,"list-map-value",pair(v->r,i),c->body[side],g),idx);
  return chain(at,exact(g,fol_value(term(v->at,q->word,i),c->body[side])));
}

static Theorem sew_patch_boundary_values(Symbol i,Symbol g,void *pointer){
  const SewBoundary *c=pointer;const SewMatch *m=c->match;const DiskRegion *v=&m->disk.v;
  DefinitionState *s=v->s;Symbol b=context.Bvar0;
  Symbol lr=unary(v->len,c->mapped[1]),l0=unary(v->len,unary(v->normal,c->mapped[0]));
  Symbol reverse=require_color_reverse_index(s),j=term(reverse,l0,i);
  Theorem r=logic_extract(g,set_in(i,lr)),remNorm=list(s,"list-length-normalized",m->rem.v.r,Y,g);
  Theorem rLen=chain(logic_weaken(g,c->mappedLength[1]),logic_eq_symmetry(remNorm));
  Theorem in=move_set(i,r,rLen);
  Theorem mapped=sew_mapped_value(c,1,i,in);
  Theorem seam=apply(fol_all_eliminate(logic_weaken(g,c->rows),i),in);

  Theorem common=logic_weaken(g,c->seamLength);
  Theorem inDisk=move_set(i,r,common);
  Theorem rev=apply(fact(s,"patch-reverse-value",c->mapped[0],i,g),inDisk);
  Theorem normLen=list(s,"list-length-normalized",c->mapped[0],Y,g);
  Theorem oldLen=chain(chain(normLen,logic_weaken(g,c->mappedLength[0])),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  Theorem typed=list(s,"list-map-valid",v->r,c->body[0],g);
  Theorem normal=apply(list(s,"to-list-identity",c->mapped[0],Y,g),typed);
  Theorem index=fol_object_congruence(oldLen,term(reverse,b,ctx_lift(i)));
  Symbol k=term(reverse,m->disk.length,i);
  Theorem jSize=move_set(i,inDisk,oldLen);
  Theorem nat=list(s,"list-length-natural",m->disk.word,Y,g);
  Theorem kIn=logic_and_right(apply(fact(s,"color-reverse-index-bound",m->disk.length,i,g),bool_implications_conjoin(nat,jSize)));
  Theorem atDisk=sew_mapped_value(c,0,k,kIn);
  Theorem projection=cut_graph_agreement(v,j,normal);
  Theorem reindex=fol_object_congruence(index,term(v->at,ctx_lift(c->mapped[0]),b));
  Theorem yIn=list_index_range(s,m->disk.word,k,logic_weaken(g,m->disk.typed),kIn);
  Symbol y=term(v->at,m->disk.word,k);
  Theorem live=disk_bounded_member(y,v->rim,v->darts,m->disk.bounds,yIn);
  Theorem tag=sew_disk_tag(m,y,live);
  Theorem rhs=chain(chain(chain(chain(rev,projection),reindex),atDisk),tag);

  Symbol first=unary(v->normal,m->disk.word),n1=unary(v->len,first),k1=term(reverse,n1,i);
  Theorem wLen=list(s,"list-length-normalized",m->disk.word,Y,g);
  Theorem iIn=move_set(i,jSize,logic_eq_symmetry(wLen));
  Theorem wd=apply(fact(s,"patch-reverse-value",m->disk.word,i,g),iIn);
  Theorem id=list(s,"to-list-idempotent",v->r,Y,g);
  Theorem at=cut_graph_agreement(v,k1,id);
  Theorem adjust=fol_object_congruence(wLen,term(reverse,b,ctx_lift(i)));
  Theorem value=chain(chain(wd,at),fol_object_congruence(adjust,term(v->at,ctx_lift(m->disk.word),b)));
  Theorem lhs=chain(chain(mapped,seam),fol_object_congruence(value,pair(boolean.False,b)));
  return chain(lhs,logic_eq_symmetry(rhs));
}

static SewBoundary sew_boundary_words(const SewMatch *m,Theorem rows){
  const DiskRegion *v=&m->disk.v;DefinitionState *s=v->s;
  Symbol g=get_thm(rows)->x,b=context.Bvar0,op=require_list_map(s),rev=four_color_patch_require(s,PATCH_REVERSE_LIST);
  Symbol left=term(v->at,ctx_lift(m->hd),b),right=term(v->at,ctx_lift(m->hr),b);
  Symbol d=term(op,v->r,left),r=term(op,m->rem.v.r,right);
  Theorem a=list(s,"list-map-length",v->r,left,g),z=list(s,"list-map-length",m->rem.v.r,right,g);
  Theorem first=list(s,"list-length-normalized",v->r,Y,g),last=list(s,"list-length-normalized",m->rem.v.r,Y,g);
  Theorem dLen=chain(a,logic_eq_symmetry(first)),rLen=chain(z,logic_eq_symmetry(last));
  Theorem n1=list(s,"list-length-normalized",d,Y,g);
  Theorem common=chain(chain(chain(rLen,logic_eq_symmetry(m->sharedLength)),logic_eq_symmetry(dLen)),logic_eq_symmetry(n1));
  return (SewBoundary){.match=m,.body={left,right},.mapped={d,r},.rev=unary(rev,d),
    .rows=rows,.seamLength=common,.mappedLength={a,z}};
}

static Theorem sew_boundary_alignment(DefinitionState *s,SewBoundary *c){
  Symbol g=get_thm(c->rows)->x;
  Theorem r=list(s,"list-map-valid",c->match->rem.v.r,c->body[1],g);
  Theorem rev=fact(s,"patch-reverse-shape",c->mapped[0],Y,g);
  Theorem same=chain(c->seamLength,logic_eq_symmetry(logic_and_right(rev)));
  return list_extensionality(s,c->mapped[1],c->rev,r,logic_and_left(rev),same,sew_patch_boundary_values,c);
}

static Theorem sew_seam_image_inclusion(const SewMatch *m,Symbol mapped,bool reverse,Symbol g){
  const DiskRegion *v=&m->disk.v;
  Symbol tag=pair(boolean.False,context.Bvar0),inBody=reverse?tag:mapped,outBody=reverse?mapped:tag;
  Symbol source=set_image(v->rim,inBody),target=set_image(v->rim,outBody),z=set_subset_witness(source,target),x;
  Symbol h=both(g,set_in(z,source));
  Theorem point=snip_image_point(v->rim,inBody,z,logic_and_right(logic_assume(h)),&x);
  Theorem live=disk_bounded_member(x,v->rim,v->darts,m->disk.bounds,logic_and_left(point));
  Theorem orient=chain(exact(h,fol_value(x,mapped)),sew_disk_tag(m,x,live));
  Theorem move=reverse?logic_eq_symmetry(orient):orient;
  Theorem plain=exact(h,fol_value(x,tag));
  Theorem step=reverse?chain(plain,move):chain(move,logic_eq_symmetry(plain));
  Theorem equal=chain(logic_and_right(point),step);
  Theorem member=snip_image_include(v->rim,outBody,z,x,logic_and_left(point),equal);
  return set_subset_intro(source,target,logic_curry(member));
}

static Theorem sew_seam_range(const SewBoundary *c){
  const DiskRegion *d=&c->match->disk.v;DefinitionState *s=d->s;
  Symbol g=get_thm(c->rows)->x,b=context.Bvar0,body=c->body[0],tag=pair(boolean.False,b);
  Symbol map=set_image(d->rim,body),named=set_image(d->rim,tag),rim=term(require_function_graph(s),d->rim,tag);
  Theorem to=sew_seam_image_inclusion(c->match,body,false,g),from=sew_seam_image_inclusion(c->match,body,true,g);
  Theorem eq=fol_rewrite(bool_implications_conjoin(to,from),set_extensionality(map,named));
  Theorem src=list(s,"list-map-image",d->r,body,g);
  Theorem dest=sew_graph_range(s,g,rim,proof_refl(rim));
  return chain(chain(src,eq),logic_eq_symmetry(dest));
}

static Theorem sew_patch_build(DefinitionState *s,Theorem guard){
  Symbol g=get_thm(guard)->x,b=context.Bvar0,im=require_function_image(s),fn=require_function_graph(s);
  SewMatch m=sew_match_data(s,X,Y,guard);
  const DiskRegion *d=&m.disk.v,*r=&m.rem.v;
  Symbol H=unary(im,m.hd),J=unary(im,m.hr),Q=unary(im,term(fn,m.rem.core,pair(boolean.True,b)));
  Symbol S=unary(im,term(fn,d->rim,pair(boolean.False,b))),D=set_union2(H,Q);
  Symbol ambient=term(require_map_sew_map(s),X,Y),carrier=unary(require_map_darts(s),ambient);
  Theorem injections=apply(fact(s,"map-sew-injections",X,Y,g),guard);
  Theorem geometry=apply(fact(s,"map-sew-field-laws",X,Y,g),guard),info=logic_and_right(geometry);
  Theorem partitions=apply(fact(s,"map-sew-carrier-partitions",X,Y,g),guard);
  Theorem details=logic_and_right(logic_and_right(partitions)),disjoint=logic_and_left(details),remJoin=logic_and_right(details);
  Theorem carrierEq=logic_and_left(info),fields=logic_and_right(info);
  Theorem maps=bool_implications_conjoin(logic_and_left(geometry),bool_implications_conjoin(m.disk.valid,m.rem.valid));

  Theorem extra=logic_and_right(injections),bothInj=logic_and_left(injections);
  Theorem h=logic_and_left(bothInj),j=logic_and_right(bothInj);
  Theorem diskBelow=truth(g,set_union_inclusion(H,Q,false)),qBelow=truth(g,set_union_inclusion(H,Q,true));
  Theorem seamRaw=sew_graph_range(s,g,term(fn,d->rim,pair(boolean.False,b)),proof_refl(term(fn,d->rim,pair(boolean.False,b))));
  Theorem diskRaw=sew_graph_range(s,g,m.hd,opened(require_map_sew_disk_injection(s),d->m,d->m));
  Theorem rawSub=set_image_monotone(d->rim,d->darts,pair(boolean.False,b));
  Theorem sub=apply(truth(g,rawSub),m.disk.bounds);
  Theorem left=fol_object_congruence(logic_eq_symmetry(seamRaw),set_subset(b,ctx_lift(view(get_thm(diskRaw)->y,equality_axioms.Eq).y)));
  Theorem right=fol_object_congruence(logic_eq_symmetry(diskRaw),set_subset(ctx_lift(S),b));
  Theorem sBelow=rewrite(sub,chain(left,right));
  Theorem sIn=cut_subset_chain(S,H,D,sBelow,diskBelow);
  Theorem jBelow=apply(truth(g,set_union_subset(Q,S,D)),bool_implications_conjoin(qBelow,sIn));
  jBelow=rewrite(jBelow,fol_object_congruence(logic_eq_symmetry(remJoin),set_subset(b,ctx_lift(D))));
  Theorem carrierSub=fol_object_congruence(logic_eq_symmetry(carrierEq),set_subset(ctx_lift(H),b));
  Theorem remSub=fol_object_congruence(logic_eq_symmetry(carrierEq),set_subset(ctx_lift(J),b));
  Theorem dValid=bool_implications_conjoin(logic_and_left(h),bool_implications_conjoin(logic_and_right(h),rewrite(diskBelow,carrierSub)));
  Theorem rValid=bool_implications_conjoin(logic_and_left(j),bool_implications_conjoin(logic_and_right(j),rewrite(jBelow,remSub)));
  Theorem combined=bool_implications_conjoin(dValid,rValid);

  SewBoundary words=sew_boundary_words(&m,logic_and_left(extra));
  Theorem align=sew_boundary_alignment(s,&words),range=sew_seam_range(&words);
  Theorem cycles=bool_implications_conjoin(m.disk.cycle,bool_implications_conjoin(m.rem.cycle,align));
  Theorem complement=apply(truth(g,set_disjoint_union_difference(H,Q)),disjoint);
  Theorem outside=chain(fol_object_congruence(carrierEq,set_difference(b,ctx_lift(H))),complement);
  Theorem patchImage=chain(remJoin,cut_union_congruence(logic_eq_symmetry(outside),logic_eq_symmetry(range)));
  Theorem result=bool_implications_conjoin(maps,bool_implications_conjoin(combined,
    bool_implications_conjoin(cycles,bool_implications_conjoin(patchImage,fields))));
  Symbol patch=term(require_map_sew_patch(s),X,Y);
  Theorem def=opened(four_color_patch_require(s,PATCH_VALID),patch,patch);
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(def)->f),def);
}

static Theorem sew_patch_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-sew-injections","map-sew-carrier-partitions","map-sew-field-laws","patch-reverse-shape",
    "patch-reverse-value","color-reverse-index-bound"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-valid","list-length-natural",
    "list-length-normalized","list-map-valid","list-map-length","list-map-value","list-map-image"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_range(s,X,Y);(void)fun_graph_value(s,X,Y,X);
  FolOperator ops[]={{require_map_sew_boundary_data(s),0,2},{require_map_sew_disk_injection(s),0,1},{require_map_sew_remainder_injection(s),0,2},
    {require_map_sew_map(s),0,2},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},
    {require_injective_function(s),0,1},{require_inverse(s),0,1},{require_function_image(s),0,1},{require_function_graph(s),2,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_color_reverse_index(s),0,2},{require_select(s),2,2},
    {sets.Disjoint,0,2},{sets.Union2,0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(sew_patch_build(s,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
