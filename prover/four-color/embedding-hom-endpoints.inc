static Theorem hom_cons_positive(const OccurrenceHomRing *c,Symbol x,Symbol tail,Symbol g){
  DefinitionState *s=c->v->s;
  Symbol zero=boolean.False,n=unary(c->len,tail),next=unary(require_natural_successor(s),n);
  Theorem positive=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(zero,next));
  Theorem length=kernel_path_list(s,"list-cons-length",x,tail,g);
  return move_set(zero,positive,logic_eq_symmetry(length));
}

static Theorem hom_ambient_closing_link(const OccurrenceHomRing *c,Theorem ring){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(ring)->x,a=v->target,z=boolean.False,b=context.Bvar0;
  Symbol last=term(c->last,c->image,z),first=term(v->at,unary(c->norm,c->image),z);
  Symbol body=term(c->link,ctx_lift(a),b);
  Theorem display=fol_rewrite(ring,opened(require_map_occurrence_hom_ring(s),X,Y));
  Theorem simple=logic_and_right(logic_and_right(logic_and_right(display)));
  Theorem cycle=logic_and_right(logic_and_right(apply(fact(s,"map-rlink-ring-list-cycle",a,c->image,g),simple)));
  Theorem unroll=rewrite(cycle,kernel_path_list(s,"list-cycle-path",c->image,body,g));
  Theorem size=kernel_path_list(s,"list-map-length",c->word,c->mapper,g);
  Theorem live=move_set(z,hom_cons_positive(c,c->head,c->tail,g),logic_eq_symmetry(size));
  Theorem active=set_member_nonempty(unary(c->len,c->image),z,live);
  Theorem closure=hom_read_link(s,a,last,first,apply(logic_and_right(unroll),active));
  Theorem asCons=fol_object_congruence(c->imageCons,term(c->last,b,ctx_lift(z)));
  Theorem tail=kernel_path_list(s,"list-last-or-cons",pair(c->imageHead,c->imageTail),z,g);
  Theorem end=chain(chain(asCons,tail),hom_image_last(c,c->head));
  Theorem isList=kernel_path_list(s,"list-map-valid",c->word,c->mapper,g);
  Theorem normal=apply(kernel_path_list(s,"to-list-identity",c->image,Y,g),isList);
  Theorem cast=fol_object_congruence(chain(normal,c->imageCons),term(v->at,b,ctx_lift(z)));
  Theorem head=chain(cast,kernel_path_list(s,"list-cons-head",c->imageHead,c->imageTail,g));
  Theorem pairValue=logic_eq_congruence(boolean.Pair,end,head);
  return rewrite(closure,fol_object_congruence(pairValue,term(c->link,ctx_lift(a),b)));
}

typedef struct {
  DefinitionState *s;
  Symbol m,at,edge,link,kernel,p,z,w,mirror,norm,len,range,original,footprint;
  Theorem occurs,minimal,cover,path,typed,identity,natural,successor;
} HomPrefix;

static Theorem hom_prefix_lift_bound(const HomPrefix *p,Symbol i,Theorem in,bool following){
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,n=unary(p->len,p->p),succ=require_successor(s),point=following?unary(succ,i):i;
  Theorem step;
  if(following){
    Symbol natural=require_natural(s);
    Theorem nNat=logic_weaken(g,p->natural),iNat=apply(hom_set_law(s,"nat-member",n,i,g),bool_implications_conjoin(nNat,in));
    Theorem ord=bool_implications_conjoin(logic_and_left(fol_rewrite(iNat,opened(natural,i,i))),logic_and_left(fol_rewrite(nNat,opened(natural,n,n))));
    Theorem comparison=apply(hom_set_law(s,"ordinal-successor-comparison",i,n,g),ord);
    step=rewrite(in,logic_eq_symmetry(comparison));
  }else{
    Theorem select=logic_or_intro(in,eq_value(i,n),false);
    step=rewrite(select,logic_eq_symmetry(hom_set_law(s,"successor-membership",n,i,g)));
  }
  return move_set(point,step,logic_eq_symmetry(logic_weaken(g,p->successor)));
}

static Theorem hom_prefix_kernel_at(const HomPrefix *p,Symbol i,Theorem in){
  DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,w=unary(p->norm,p->w),point=term(p->at,w,i);
  Theorem size=kernel_path_list(s,"list-length-normalized",p->w,Y,g);
  Theorem bound=move_set(i,in,logic_eq_symmetry(size));
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem member=list_index_range(s,w,i,logic_weaken(g,p->typed),bound);
  fol_fold_end(&raw);
  return occurrence_subset_member(p->footprint,p->kernel,point,p->cover,member);
}

static Theorem hom_prefix_edge(const HomPrefix *p,Symbol x,Theorem on){
  DefinitionState *s=p->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,link=p->link,m=p->m,word=unary(p->norm,p->w),i;
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem parts=list_range_witness(s,p->p,x,on,&i);
  fol_fold_end(&raw);
  Symbol j=unary(require_successor(s),i),u=term(p->at,word,i),v=term(p->at,word,j);
  Theorem iIn=logic_and_left(parts),left=hom_prefix_lift_bound(p,i,iIn,false),right=hom_prefix_lift_bound(p,i,iIn,true);
  Symbol body=term(link,ctx_lift(m),b);
  Theorem rows=fol_rewrite(logic_weaken(g,p->path),opened(require_list_path(s),p->w,body));
  Theorem step=hom_read_link(s,m,u,v,apply(fol_all_eliminate(rows,i),bool_implications_conjoin(left,right)));
  Theorem core=bool_implications_conjoin(hom_prefix_kernel_at(p,i,left),bool_implications_conjoin(hom_prefix_kernel_at(p,j,right),step));
  Theorem geometry=bool_implications_conjoin(logic_weaken(g,p->occurs),bool_implications_conjoin(logic_weaken(g,p->minimal),core));
  Theorem preserves=apply(fact(s,"embedding-occurs-kernel-rlink",X,pair(u,v),g),geometry);
  Theorem t=apply(kernel_path_list(s,"list-snoc-old-value",p->p,pair(p->z,i),g),iIn);
  Theorem display=fol_object_congruence(logic_weaken(g,p->identity),term(p->at,b,ctx_lift(i)));
  Theorem equal=chain(chain(display,t),logic_eq_symmetry(logic_and_right(parts)));
  Theorem same=fol_object_congruence(equal,term(p->at,ctx_lift(p->edge),b));
  return rewrite(logic_and_left(preserves),logic_eq_argument(sets.In,same,p->kernel,false));
}

static Theorem hom_prefix_cover(const HomPrefix *p){
  DefinitionState *s=p->s;
  Symbol g=get_thm(p->cover)->x,b=context.Bvar0,r=unary(p->range,unary(p->norm,p->mirror));
  Theorem asUnion=kernel_path_list(s,"list-snoc-image",p->p,p->z,g);
  Theorem range=fol_object_congruence(p->identity,unary(p->range,b));
  Theorem unioned=chain(range,asUnion),incl=truth(g,set_union_inclusion(p->original,set_singleton(p->z),false));
  Theorem subset=rewrite(incl,fol_object_congruence(logic_eq_symmetry(unioned),set_subset(ctx_lift(p->original),b)));
  Theorem first=apply(truth(g,set_subset_transitive(p->original,p->footprint,p->kernel)),bool_implications_conjoin(subset,p->cover));

  Symbol w=set_subset_witness(r,p->kernel),h=both(g,set_in(w,r)),body=term(p->at,ctx_lift(p->edge),b);
  Theorem typed=logic_and_left(fact(s,"ring-mirror-shape",p->m,p->p,h));
  Theorem norm=apply(kernel_path_list(s,"to-list-identity",p->mirror,Y,h),typed);
  Theorem displayed=chain(fol_object_congruence(norm,unary(p->range,b)),fact(s,"ring-mirror-range",p->m,p->p,h));
  Theorem exists=fol_rewrite(move_set(w,logic_and_right(logic_assume(h)),displayed),set_image_membership(w,p->original,body));
  Symbol x=fol_witness(get_thm(exists)->y,true),ex=term(p->at,p->edge,x);
  Theorem data=fol_exists_eliminate(exists),mate=hom_prefix_edge(p,x,logic_and_left(data));
  Theorem eq=fol_align_conclusion(logic_and_right(data),eq_value(w,ex));
  Theorem moved=rewrite(mate,logic_eq_argument(sets.In,logic_eq_symmetry(eq),p->kernel,false));
  Theorem second=set_subset_intro(r,p->kernel,logic_curry(moved));
  return bool_implications_conjoin(first,second);
}

static Theorem hom_kernel_prefix_mates(DefinitionState *s,Theorem input){
  Symbol g=get_thm(input)->x,m=p0(p0(X)),r=p1(p0(X)),p=p0(Y),z=p1(Y),w=term(require_list_snoc(s),p,z);
  Symbol norm=require_to_list(s),range=require_function_image(s),len=require_list_length(s),n=unary(len,p),b=context.Bvar0;
  Theorem headers=logic_and_right(input),given=logic_and_right(headers);
  Theorem typed=kernel_path_list(s,"list-snoc-valid",p,z,g),length=kernel_path_list(s,"list-snoc-length",p,z,g);
  Theorem nat=kernel_path_list(s,"list-length-natural",p,Y,g),fix=apply(hom_arithmetic_law(s,"to-nat-identity",n,Y,g),nat);
  Symbol ns=require_natural_successor(s),succ=require_successor(s);
  Theorem from=chain(exact(g,opened(ns,n,n)),fol_object_congruence(fix,unary(succ,b)));
  HomPrefix d={.s=s,.m=m,.at=require_graph_apply(s),.edge=unary(require_map_edge(s),m),.link=require_map_rlink(s),
    .kernel=term(require_map_ring_kernel(s),m,r),.p=p,.z=z,.w=w,.mirror=term(require_map_mirror_ring(s),m,p),
    .norm=norm,.len=len,.range=range,.original=unary(range,unary(norm,p)),.footprint=unary(range,unary(norm,w)),
    .occurs=logic_and_left(input),.minimal=logic_and_left(headers),.cover=logic_and_left(given),.path=logic_and_right(given),
    .typed=kernel_path_list(s,"to-list-valid",w,Y,g),.identity=apply(kernel_path_list(s,"to-list-identity",w,Y,g),typed),
    .natural=nat,.successor=chain(length,from)};
  return hom_prefix_cover(&d);
}
