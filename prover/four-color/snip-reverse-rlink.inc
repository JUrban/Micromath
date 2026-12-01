typedef struct {
  const DiskRegion *v;
  Symbol old,word,n,nn,reverse,range;
  SnipFaceSpace face;
  Theorem plain,simple,normal,length,oldTyped,oldRows,rimBelow;
} ReverseRlink;

typedef struct {
  Symbol i,j,x,y;
  Theorem index,reflected,value;
} ReverseRlinkEntry;

static Symbol rev_rlink_index(const ReverseRlink *c,Symbol i){
  return term(c->reverse,c->n,i);
}

static Theorem rev_rlink_index_fact(const ReverseRlink *c,const char *name,Symbol i,Theorem in){
  const DiskRegion *v=c->v;Symbol g=get_thm(in)->x;
  Theorem natural=list(v->s,"list-length-natural",c->old,Y,g);
  return apply(fact(v->s,name,c->n,i,g),bool_implications_conjoin(natural,in));
}

static ReverseRlinkEntry rev_rlink_entry(const ReverseRlink *c,Symbol i,Theorem in){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,j=rev_rlink_index(c,i),x=term(v->at,c->old,j),y=term(v->at,c->word,i);
  Theorem reflect=logic_and_right(rev_rlink_index_fact(c,"color-reverse-index-bound",i,in));
  Theorem value=apply(fact(s,"ring-mirror-at",v->data,i,g),in);
  Theorem actual=chain(cut_graph_agreement(v,i,logic_weaken(g,c->normal)),value);
  return (ReverseRlinkEntry){i,j,x,y,in,reflect,actual};
}

static Theorem rev_rlink_old_member(const ReverseRlink *c,Symbol j,Theorem bound){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,x=term(v->at,c->old,j),k=cut_cyclic_next(s,c->n,j),y=term(v->at,c->old,k);
  Theorem step=apply(fol_all_eliminate(logic_weaken(g,c->oldRows),j),bound);
  Theorem def=opened(require_map_rlink(s),v->m,pair(x,y));
  return logic_and_right(fol_rewrite(fol_align_conclusion(step,get_thm(def)->out),def));
}

static Theorem rev_rlink_entry_bounded(const ReverseRlink *c,const ReverseRlinkEntry *p){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(p->value)->x;
  Theorem in=list_index_range(v->s,c->old,p->j,logic_weaken(g,c->oldTyped),p->reflected);
  Theorem live=disk_bounded_member(p->x,v->rim,v->darts,c->rimBelow,in);
  Theorem edge=disk_field_bound(v,0,p->x,live);
  return move_point(v->darts,edge,logic_eq_symmetry(p->value));
}

static Theorem rev_rlink_boundary_subset(const ReverseRlink *c,Symbol reversed){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->simple)->x,x=set_subset_witness(c->range,v->darts),h=both(g,set_in(x,c->range)),i;
  Theorem get=list_range_witness(s,reversed,x,logic_and_right(logic_assume(h)),&i);
  Theorem at=move_set(i,logic_and_left(get),logic_eq_symmetry(list(s,"list-length-normalized",reversed,Y,h)));
  Theorem in=move_set(i,at,logic_weaken(h,c->length));
  ReverseRlinkEntry row=rev_rlink_entry(c,i,in);
  Theorem typed=rev_rlink_entry_bounded(c,&row);
  Theorem value=move_point(v->darts,typed,logic_eq_symmetry(logic_and_right(get)));
  return set_subset_intro(c->range,v->darts,logic_curry(value));
}

static Theorem rev_rlink_face_class(const ReverseRlink *c,const ReverseRlinkEntry *p){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(p->value)->x,b=context.Bvar0,op=require_map_face_orbit(s),ex=term(v->at,v->edge,p->x);
  Symbol k=cut_cyclic_next(s,c->n,p->j),y=term(v->at,c->old,k);
  Theorem live=rev_rlink_old_member(c,p->j,p->reflected);
  Theorem raw=move_set(y,live,exact(g,snip_face_view(&c->face,ex)));
  Theorem equal=snip_face_same(&c->face,ex,y,raw);
  Theorem start=fol_object_congruence(p->value,term(op,ctx_lift(v->m),b));
  Theorem compare=chain(exact(g,snip_face_view(&c->face,ex)),equal);
  return chain(chain(start,compare),exact(g,proof_symm(snip_face_view(&c->face,y))));
}

static Theorem rev_rlink_recover_indices(const ReverseRlink *c,const ReverseRlinkEntry *a,const ReverseRlinkEntry *z,Theorem match){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(match)->x,b=context.Bvar0,j=a->j,k=z->j,n=ctx_lift(c->n);
  Symbol ja=cut_cyclic_next(s,c->n,j),ka=cut_cyclic_next(s,c->n,k);
  Theorem first=rev_rlink_face_class(c,a),second=rev_rlink_face_class(c,z);
  Theorem coincide=chain(chain(logic_eq_symmetry(first),match),second);
  Theorem iIn=apply(list(s,"list-cyclic-index",c->old,j,g),a->reflected),kIn=apply(list(s,"list-cyclic-index",c->old,k,g),z->reflected);
  Theorem rows=apply(fact(s,"map-rlink-ring-face-indices",v->data,pair(ja,ka),g),
    bool_implications_conjoin(logic_weaken(g,c->simple),bool_implications_conjoin(iIn,kIn)));
  Theorem nextEq=rewrite(coincide,rows);
  Symbol previous=term(c->reverse,n,cut_cyclic_next(s,n,term(c->reverse,n,b)));
  Theorem same=fol_object_congruence(nextEq,previous);
  Theorem firstInv=logic_and_right(logic_and_right(apply(fact(s,"ring-cyclic-inverse",c->old,j,g),a->reflected)));
  Theorem secondInv=logic_and_right(logic_and_right(apply(fact(s,"ring-cyclic-inverse",c->old,k,g),z->reflected)));
  Theorem indices=chain(chain(logic_eq_symmetry(firstInv),same),secondInv);
  Theorem reflect=fol_object_congruence(indices,term(c->reverse,n,b));
  Theorem ai=rev_rlink_index_fact(c,"ring-reverse-index-involution",a->i,a->index);
  Theorem zi=rev_rlink_index_fact(c,"ring-reverse-index-involution",z->i,z->index);
  return chain(chain(logic_eq_symmetry(ai),reflect),zi);
}

static Theorem rev_rlink_injective(const ReverseRlink *c,Symbol graph){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(c->simple)->x;
  ThmBody def=view(graph,require_function_graph(s));
  Symbol all=fun_graph_injectivity_predicate(def.x,def.y),t=fol_witness(all,false),i=p0(t),j=p1(t);
  ThmBody row=view(get_thm(fol_evaluate(t,fol_body(all,false)))->f,boolean.Impl),test=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test.x),op=require_map_face_orbit(s);
  Theorem bound=logic_extract(k,row.x),cast=logic_weaken(k,c->length);
  ReverseRlinkEntry a=rev_rlink_entry(c,i,move_set(i,logic_and_left(bound),cast));
  ReverseRlinkEntry b=rev_rlink_entry(c,j,move_set(j,logic_and_right(bound),cast));
  Theorem equal=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(op,v->m,a.y),term(op,v->m,b.y)));
  Theorem result=rev_rlink_recover_indices(c,&a,&b,equal);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,test.y))));
  return cut_graph_injection(s,def.x,def.y,rows);
}

static Theorem rev_rlink_cycle_row(const ReverseRlink *c,Symbol all){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->simple)->x,i=fol_witness(all,false),b=context.Bvar0;
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),j=cut_cyclic_next(s,c->n,i),jR=cut_cyclic_next(s,c->nn,i);
  Theorem bound=move_set(i,logic_and_right(logic_assume(h)),logic_weaken(h,c->length));
  Theorem next=apply(list(s,"list-cyclic-index",c->old,i,h),bound);
  ReverseRlinkEntry a=rev_rlink_entry(c,i,bound),end=rev_rlink_entry(c,j,next);
  Theorem cycle=apply(fact(s,"ring-reverse-cyclic-index",c->old,i,h),bound);
  Theorem in=rev_rlink_old_member(c,end.j,end.reflected);
  Symbol Eold=term(v->at,v->edge,end.x),intermediate=cut_cyclic_next(s,c->n,end.j),aNext=term(v->at,c->old,intermediate);
  Theorem point=fol_object_congruence(cycle,term(v->at,ctx_lift(c->old),b));
  Symbol orb=require_map_face_orbit(s),aFace=term(orb,v->m,a.x),oldNextFace=term(orb,v->m,Eold);
  Theorem relation=move_point(oldNextFace,fol_align_conclusion(in,set_in(aNext,oldNextFace)),point);
  Theorem known=move_set(a.x,relation,exact(h,snip_face_view(&c->face,Eold)));
  Theorem inverse=apply(fact(s,"orbit-symmetric",c->face.space,pair(Eold,a.x),h),
    bool_implications_conjoin(logic_weaken(h,c->face.finite),bool_implications_conjoin(logic_weaken(h,c->face.permutation),known)));
  Theorem before=move_set(Eold,inverse,exact(h,proof_symm(snip_face_view(&c->face,a.x))));
  before=fol_align_conclusion(before,set_in(Eold,aFace));
  Symbol Ed=term(v->at,v->edge,a.y);
  Theorem aRim=list_index_range(s,c->old,a.j,logic_weaken(h,c->oldTyped),a.reflected);
  Theorem valid=disk_bounded_member(a.x,v->rim,v->darts,c->rimBelow,aRim);
  Theorem plain=fol_rewrite(logic_weaken(h,c->plain),opened(require_map_plain(s),v->m,v->m));
  Theorem involution=logic_and_left(apply(fol_all_eliminate(plain,a.x),valid));
  Theorem source=chain(fol_object_congruence(a.value,term(v->at,ctx_lift(v->edge),b)),involution);
  source=fol_align_conclusion(source,eq_value(Ed,a.x));
  Theorem newFace=fol_object_congruence(logic_eq_symmetry(source),term(orb,ctx_lift(v->m),b));
  Theorem oldEnd=move_point(term(orb,v->m,Ed),move_set(Eold,before,newFace),logic_eq_symmetry(end.value));
  Symbol si=unary(require_natural_successor(s),i);
  Theorem endCast=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,c->length)),ite(eq_value(ctx_lift(si),b),boolean.False,ctx_lift(si)));
  Theorem final=move_point(term(orb,v->m,Ed),oldEnd,fol_object_congruence(endCast,term(v->at,ctx_lift(c->word),b)));
  Symbol op=require_map_rlink(s);
  Theorem def=opened(op,v->m,pair(a.y,term(v->at,c->word,jR)));
  Theorem allData=bool_implications_conjoin(rev_rlink_entry_bounded(c,&a),final);
  Theorem output=fol_rewrite_reverse(fol_align_conclusion(allData,get_thm(def)->f),def);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(output,row.y)));
}

static Theorem snip_reverse_rlink(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,q=term(require_map_mirror_ring(s),v->m,v->r);
  Symbol old=unary(v->normal,v->r),word=unary(v->normal,q),n=unary(v->len,old),nn=unary(v->len,word);
  Symbol op=require_map_simple_rlink_ring(s),range=unary(v->image,word);
  Theorem simple=logic_and_right(given);
  Theorem shape=fact(s,"ring-mirror-shape",v->m,v->r,g),typed=logic_and_left(shape);
  Theorem normalize=apply(list(s,"to-list-identity",q,Y,g),typed);
  Theorem len=chain(fol_object_congruence(normalize,unary(v->len,b)),logic_and_right(shape));
  Theorem orig=fol_rewrite(simple,opened(op,v->m,v->r));
  ReverseRlink c={.v=v,.old=old,.word=word,.n=n,.nn=nn,.reverse=require_color_reverse_index(s),.range=range,
    .face=snip_face_space(v,g),.plain=logic_and_left(given),.simple=simple,.normal=normalize,
    .length=len,.oldTyped=list(s,"to-list-valid",v->r,Y,g),.oldRows=logic_and_right(logic_and_right(orig)),
    .rimBelow=logic_and_left(orig)};
  Theorem def=opened(op,v->m,q);
  ThmBody body=view(get_thm(def)->f,boolean.And),rest=view(body.y,boolean.And);
  Theorem carrier=rev_rlink_boundary_subset(&c,q),cycle=rev_rlink_cycle_row(&c,rest.y);
  Symbol graph=view(rest.x,require_injective_function(s)).x;
  Theorem inj=rev_rlink_injective(&c,graph);
  Theorem result=bool_implications_conjoin(carrier,bool_implications_conjoin(inj,cycle));
  return fol_rewrite_reverse(fol_align_conclusion(result,get_thm(def)->f),def);
}

static Theorem snip_reverse_rlink_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"ring-mirror-shape","ring-mirror-at","ring-reverse-cyclic-index","ring-reverse-index-involution",
    "color-reverse-index-bound","ring-cyclic-inverse","map-rlink-ring-face-indices","map-permutations",
    "permutation-closed-carrier","map-closed-carrier","orbit-equal","orbit-symmetric"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","list-length-normalized","list-length-valid","list-length-natural","list-cyclic-index"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_graph_injective(s,X,Y);
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{require_map_plain(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},{require_is_list(s),0,1},
    {require_color_reverse_index(s),0,2},{require_natural_successor(s),0,1},{require_map_rlink(s),0,2},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_function_graph(s),2,2},{require_injective_function(s),0,1},{require_permutation_on(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_reverse_rlink(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
