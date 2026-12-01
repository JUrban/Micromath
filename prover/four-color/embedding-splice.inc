typedef struct {
  const OccurrenceFaces *v;
  Symbol x,p,word,rim,area,step,link,classes,range,norm,cons,snoc,len,last,node,mate;
  Theorem valid,nodeClosed,rimInside,cycle,unique,regionKernel;
} OccurrenceSplice;

static Theorem splice_list(const OccurrenceSplice *c,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(c->v->s,name,a,b));
}

static Symbol splice_range(const OccurrenceSplice *c,Symbol x){
  return unary(c->range,unary(c->norm,x));
}

static Theorem splice_cons_range(const OccurrenceSplice *c,Symbol x,Symbol p,Symbol g){
  Symbol w=term(c->cons,x,p),b=context.Bvar0;
  Theorem typed=splice_list(c,"list-cons-valid",x,p,g);
  Theorem norm=apply(splice_list(c,"to-list-identity",w,Y,g),typed);
  return chain(fol_object_congruence(norm,unary(c->range,b)),exact(g,list_cons_image(c->v->s,x,p)));
}

static Theorem splice_head_rim(const OccurrenceSplice *c,Theorem displayed){
  Symbol g=get_thm(displayed)->x,one=set_singleton(c->x),tail=splice_range(c,c->p);
  Theorem exact=fol_rewrite_reverse(truth(g,eq_reflexive(c->x)),set_singleton_membership(c->x,c->x));
  Theorem unioned=fol_rewrite_reverse(logic_or_intro(exact,set_in(c->x,tail),false),set_union2_membership(c->x,one,tail));
  return move_set(c->x,unioned,logic_eq_symmetry(displayed));
}

static Theorem splice_node_successor(const OccurrenceSplice *c,Symbol x,Theorem inside){
  const OccurrenceFaces *v=c->v;
  return occurrence_closed_value(v->s,c->area,c->node,x,c->nodeClosed,inside);
}

static Theorem splice_kernel_at(const OccurrenceSplice *c,Symbol x,Theorem inside){
  return occurrence_subset_member(c->area,c->v->kernel,x,c->regionKernel,inside);
}

static Theorem splice_face_mate(const OccurrenceSplice *c,Theorem xLive,Theorem tLive){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xLive)->x,b=context.Bvar0,t=c->mate;
  Symbol spoke=require_map_spoke(s),u=term(v->at,c->node,c->x);
  Theorem next=apply(fact(s,"map-spoke-inverse",v->source,c->x,g),bool_implications_conjoin(c->valid,xLive));
  Theorem law=logic_and_right(logic_and_right(logic_and_right(next)));
  FolFold raw;fol_unfold_begin(&raw,spoke);
  Theorem same=chain(exact(g,proof_symm(opened(spoke,v->source,u))),law);
  Symbol faceOf=term(v->at,v->old.face,t);
  same=fol_align_conclusion(same,eq_value(faceOf,c->x));
  fol_fold_end(&raw);
  Theorem first=occurrence_face_step(&v->old,t,tLive);
  Theorem move=fol_object_congruence(same,term(v->old.orbit,ctx_lift(v->old.space),b));
  Theorem result=chain(first,move);
  Theorem at=chain(chain(exact(g,occurrence_face_view(&v->old,t)),result),
    exact(g,proof_symm(occurrence_face_view(&v->old,c->x))));
  return at;
}

static Theorem splice_extend_path(const OccurrenceSplice *c,Theorem tLive,Theorem faceEq){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(tLive)->x,zero=boolean.False,b=context.Bvar0,n=unary(c->len,c->p);
  Symbol m=v->source,x=c->x,t=c->mate,w=c->word,p=c->p,lst=term(c->last,w,zero);
  Symbol hd=term(v->at,unary(c->norm,w),zero),last=term(c->last,p,x);
  Theorem read=splice_list(c,"list-cycle-path",w,c->step,g);
  Theorem parts=rewrite(c->cycle,read);
  Theorem length=splice_list(c,"list-cons-length",x,p,g);
  Symbol successor=unary(require_natural_successor(s),n);
  Theorem yes=fol_align_conclusion(truth(g,proof_symm(four_color_zero_successor_member(s,n))),set_in(zero,successor));
  Theorem positive=move_set(zero,yes,logic_eq_symmetry(length));
  Theorem active=set_member_nonempty(unary(c->len,w),zero,positive);
  Theorem row=apply(logic_and_right(parts),active);
  Symbol args=pair(lst,hd),rhs=term(c->link,m,args);
  Theorem value=fol_evaluate(args,c->step);
  Theorem round=ite_round_definition(ctx_let(args,c->step));
  Theorem openedRow=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(value)->out)),value);
  Theorem circle=fol_rewrite(fol_align_conclusion(row,get_thm(openedRow)->out),openedRow);
  circle=fol_align_conclusion(circle,rhs);
  Theorem l=splice_list(c,"list-last-or-cons",pair(x,p),zero,g);
  Theorem shape=apply(splice_list(c,"to-list-identity",w,Y,g),splice_list(c,"list-cons-valid",x,p,g));
  Theorem head=chain(fol_object_congruence(shape,term(v->at,b,ctx_lift(zero))),splice_list(c,"list-cons-head",x,p,g));
  Theorem endpoints=logic_eq_congruence(boolean.Pair,l,head);
  Theorem closing=rewrite(circle,fol_object_congruence(endpoints,term(c->link,ctx_lift(m),b)));
  Theorem changes=bool_implications_conjoin(closing,bool_implications_conjoin(tLive,logic_eq_symmetry(faceEq)));
  Theorem final=apply(fact(s,"map-rlink-retarget-end",pair(m,last),pair(x,t),g),changes);
  return apply(fact(s,"map-rlink-list-path-snoc",pair(m,x),pair(p,t),g),bool_implications_conjoin(logic_and_left(parts),final));
}

static Theorem splice_extend_injective(const OccurrenceSplice *c,Theorem faceEq){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(faceEq)->x,b=context.Bvar0,m=v->source,x=c->x,t=c->mate,p=c->p;
  Symbol orbit=require_map_face_orbit(s),inj=require_injective_function(s),mapper=term(orbit,ctx_lift(m),b);
  Symbol fx=term(orbit,m,x),ft=term(orbit,m,t),P=term(c->classes,p,mapper),W=term(c->classes,c->word,mapper);
  Theorem typed=splice_list(c,"list-map-valid",c->word,mapper,g);
  Theorem normal=apply(splice_list(c,"to-list-identity",W,Y,g),typed);
  Theorem map=splice_list(c,"list-map-cons",pair(x,p),mapper,g);
  map=fol_align_conclusion(map,eq_value(W,term(c->cons,fx,P)));
  Theorem before=rewrite(c->unique,fol_object_congruence(chain(normal,map),unary(inj,b)));
  Theorem parts=rewrite(before,splice_list(c,"list-cons-injective",fx,P,g));
  Theorem absent=rewrite(logic_and_right(parts),fol_object_congruence(logic_eq_symmetry(faceEq),
    neg(set_in(b,ctx_lift(splice_range(c,P))))));
  Theorem add=apply(splice_list(c,"list-snoc-injective",P,ft,g),bool_implications_conjoin(logic_and_left(parts),absent));
  Symbol new=term(c->classes,term(c->snoc,p,t),mapper);
  Theorem mapSnoc=splice_list(c,"list-map-snoc",pair(p,t),mapper,g);
  mapSnoc=fol_align_conclusion(mapSnoc,eq_value(new,term(c->snoc,P,ft)));
  return rewrite(add,fol_object_congruence(logic_eq_symmetry(mapSnoc),unary(inj,unary(c->norm,b))));
}

static Theorem splice_extend_bound(const OccurrenceSplice *c,Theorem image,Theorem tKernel,Theorem typed){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(tKernel)->x,b=context.Bvar0,tail=splice_range(c,c->p),t=c->mate,one=set_singleton(t);
  Symbol new=term(c->snoc,c->p,t);
  Theorem smaller=truth(g,set_union_inclusion(set_singleton(c->x),tail,true));
  Theorem shapes=fol_object_congruence(logic_eq_symmetry(image),set_subset(ctx_lift(tail),b));
  Theorem inherited=rewrite(smaller,shapes);
  Theorem inside=occurrence_subset_chain(tail,c->rim,c->area,inherited,c->rimInside);
  Theorem prefix=occurrence_subset_chain(tail,c->area,v->kernel,inside,c->regionKernel);
  Theorem terminal=apply(truth(g,set_singleton_subset_member(t,v->kernel)),tKernel);
  Theorem joined=apply(truth(g,set_union_subset(tail,one,v->kernel)),bool_implications_conjoin(prefix,terminal));
  Theorem identity=apply(splice_list(c,"to-list-identity",new,Y,g),typed);
  Theorem range=chain(fol_object_congruence(identity,unary(c->range,b)),splice_list(c,"list-snoc-image",c->p,t,g));
  return rewrite(joined,fol_object_congruence(logic_eq_symmetry(range),set_subset(b,ctx_lift(v->kernel))));
}

static Theorem occurrence_splice_data(const OccurrenceFaces *v,Symbol x,Symbol p,Theorem simple,Theorem regionKernel){
  DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,r=p1(p0(X)),w=term(require_list_cons(s),x,p);
  Symbol node=unary(require_map_node(s),m),edge=unary(require_map_edge(s),m),u=term(v->at,node,x),z=term(v->at,node,u);
  Symbol link=require_map_rlink(s),area=term(require_map_disk_node_region(s),m,w),t=term(v->at,edge,u);
  Theorem embed=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,r,g),embed);
  Theorem list=apply(fact(s,"map-rlink-ring-list-cycle",m,w,g),simple);
  Theorem word=logic_and_right(list),cover=logic_and_left(list);
  Theorem closure=apply(fact(s,"map-disk-node-closed",pair(m,w),Y,g),bool_implications_conjoin(valid,cover));
  OccurrenceSplice c={.v=v,.x=x,.p=p,.word=w,.area=area,.step=term(link,ctx_lift(m),b),.link=link,
    .classes=require_list_map(s),.range=require_function_image(s),.norm=require_to_list(s),.cons=require_list_cons(s),
    .snoc=require_list_snoc(s),.len=require_list_length(s),.last=require_list_last_or(s),.node=node,.mate=t,
    .valid=valid,.nodeClosed=logic_and_left(logic_and_right(closure)),.rimInside=logic_and_left(closure),
    .cycle=logic_and_right(word),.unique=logic_and_left(word),.regionKernel=regionKernel};
  c.rim=splice_range(&c,w);
  Theorem image=splice_cons_range(&c,x,p,g);
  Theorem xRim=splice_head_rim(&c,image);
  Theorem xIn=occurrence_subset_member(c.rim,c.area,x,c.rimInside,xRim);
  Theorem uIn=splice_node_successor(&c,x,xIn),zIn=splice_node_successor(&c,u,uIn);
  Theorem xKernel=splice_kernel_at(&c,x,xIn),uKernel=splice_kernel_at(&c,u,uIn),zKernel=splice_kernel_at(&c,z,zIn);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,xKernel);
  Theorem uLive=occurrence_subset_member(v->kernel,v->old.darts,u,v->kernelSubset,uKernel);
  Theorem tLive=occurrence_field_live(&v->old,0,u,uLive);
  Theorem face=splice_face_mate(&c,xLive,tLive);
  OccurrenceNodes nodes={.faces=v,.ring=r};
  Theorem sourceFace=exact(g,proof_symm(occurrence_face_view(&v->old,x)));
  Theorem newFace=exact(g,occurrence_face_view(&v->old,t));
  Theorem raw=chain(chain(sourceFace,logic_eq_symmetry(face)),newFace);
  Theorem tKernel=occurrence_kernel_transport(&nodes,x,t,xKernel,tLive,raw);
  Theorem typed=splice_list(&c,"list-snoc-valid",p,t,g);
  Theorem path=splice_extend_path(&c,tLive,face),unique=splice_extend_injective(&c,face);
  Theorem included=splice_extend_bound(&c,image,tKernel,typed);
  Theorem p1=bool_implications_conjoin(typed,bool_implications_conjoin(path,bool_implications_conjoin(unique,included)));
  Theorem darts=bool_implications_conjoin(xKernel,bool_implications_conjoin(uKernel,zKernel));
  return bool_implications_conjoin(darts,bool_implications_conjoin(face,p1));
}
